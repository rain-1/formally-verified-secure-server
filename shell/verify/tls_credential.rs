mod deployed {
    include!("../src/credential.rs");
    use std::ops::Range;

    const CAPACITY: usize = 12000;

    fn expected_header(input: &[u8], start: usize, end: usize, tag: u8) -> Option<(usize, usize)> {
        if end - start < 2 || input[start] != tag {
            return None;
        }
        let first = usize::from(input[start + 1]);
        if first < 128 {
            Some((2, first))
        } else if first == 129 && end - start >= 3 && input[start + 2] >= 128 {
            Some((3, usize::from(input[start + 2])))
        } else if first == 130 && end - start >= 4 && input[start + 2] != 0 {
            Some((
                4,
                usize::from(input[start + 2]) * 256 + usize::from(input[start + 3]),
            ))
        } else {
            None
        }
    }

    // The reference parser carries ranges in the original input.
    fn model_field(
        input: &[u8],
        whole: Range<usize>,
        tag: u8,
    ) -> Option<(Range<usize>, Range<usize>)> {
        let (header, len) = expected_header(input, whole.start, whole.end, tag)?;
        if header + len > whole.end - whole.start {
            return None;
        }
        let body = whole.start + header;
        let stop = body + len;
        Some((body..stop, stop..whole.end))
    }

    fn assert_selected(input: &[u8], actual: Option<&[u8]>, specified: Option<Range<usize>>) {
        match (actual, specified) {
            (None, None) => {}
            // Slice pointer equality checks both the original address and the length.
            (Some(actual), Some(span)) => assert!(std::ptr::eq(actual, &input[span])),
            _ => panic!("the parser and model disagree"),
        }
    }

    fn arbitrary_len() -> usize {
        let len = kani::any();
        kani::assume(len <= CAPACITY);
        len
    }

    #[kani::proof]
    fn first_entry_matches_tls_lengths() {
        let bytes: [u8; CAPACITY] = kani::any();
        let input = &bytes[..arbitrary_len()];
        let model = || {
            if input.len() < 5 {
                return None;
            }
            let len =
                usize::from(input[0]) * 65536 + usize::from(input[1]) * 256 + usize::from(input[2]);
            let stop = 3 + len;
            if stop + 2 > input.len() {
                return None;
            }
            let ext = usize::from(input[stop]) * 256 + usize::from(input[stop + 1]);
            (stop + 2 + ext <= input.len()).then_some(3..stop)
        };
        assert_selected(input, first_certificate_entry(input), model());
    }

    #[kani::proof]
    fn reads_the_exact_tbs_field() {
        let bytes: [u8; CAPACITY] = kani::any();
        let input = &bytes[..arbitrary_len()];
        let model = || {
            let (wrapper, suffix) = model_field(input, 0..input.len(), 0x30)?;
            if !suffix.is_empty() {
                return None;
            }
            let (tbs, suffix) = model_field(input, wrapper, 0x30)?;
            let (_, signature) = model_field(input, suffix, 0x30)?;
            let (_, suffix) = model_field(input, signature, 0x03)?;
            suffix.is_empty().then_some(tbs)
        };
        assert_selected(input, certificate_tbs(input), model());
    }

    #[kani::proof]
    fn reads_the_exact_optional_version() {
        let bytes: [u8; CAPACITY] = kani::any();
        let input = &bytes[..arbitrary_len()];
        let model = || {
            let fields = 0..input.len();
            if input.is_empty() || input[0] != 0xa0 {
                return Some(fields);
            }
            let (version, fields) = model_field(input, fields, 0xa0)?;
            let (_, version_tail) = model_field(input, version, 0x02)?;
            version_tail.is_empty().then_some(fields)
        };
        assert_selected(input, after_version(input), model());
    }

    fn check_skip_fields<const N: usize>() {
        let bytes: [u8; CAPACITY] = kani::any();
        let input = &bytes[..arbitrary_len()];
        let tags: [u8; N] = kani::any();
        let model = || {
            let mut fields = 0..input.len();
            for tag in tags {
                (_, fields) = model_field(input, fields, tag)?;
            }
            Some(fields)
        };
        assert_selected(input, skip_fields(input, tags), model());
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn skips_two_exact_fields() {
        check_skip_fields::<2>();
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn skips_three_exact_fields() {
        check_skip_fields::<3>();
    }

    #[kani::proof]
    #[kani::unwind(12)]
    fn reads_the_exact_p256_point() {
        let bytes: [u8; CAPACITY] = kani::any();
        let input = &bytes[..arbitrary_len()];
        let model = || {
            let (algorithm, key_field) = model_field(input, 0..input.len(), 0x30)?;
            let (scheme, params) = model_field(input, algorithm, 0x06)?;
            let (curve, rest) = model_field(input, params, 0x06)?;
            if !rest.is_empty()
                || input[scheme] != [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]
                || input[curve] != [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]
            {
                return None;
            }
            let (bits, tail) = model_field(input, key_field, 0x03)?;
            if !tail.is_empty() || !matches!(bits.len(), 34 | 66) || input[bits.start] != 0 {
                return None;
            }
            Some(bits.start + 1..bits.end)
        };
        assert_selected(input, p256_spki(input), model());
    }

    #[kani::proof]
    fn der_step_matches_canonical_length() {
        let bytes: [u8; CAPACITY] = kani::any();
        let len = arbitrary_len();
        let tag: u8 = kani::any();
        let input = &bytes[..len];

        let expected = expected_header(input, 0, len, tag);

        let mut cursor = input;
        let value = take_der(&mut cursor, tag);
        match (
            value,
            expected.filter(|&(header, size)| header + size <= len),
        ) {
            (None, None) => assert!(std::ptr::eq(cursor, input)),
            (Some(body), Some((header, size))) => {
                assert!(std::ptr::eq(body, &input[header..header + size]));
                assert!(std::ptr::eq(cursor, &input[header + size..]));
            }
            _ => panic!("the DER parser and specification disagree"),
        }
    }
}
