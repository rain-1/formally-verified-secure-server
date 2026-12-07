#!/usr/bin/env python3
"""Plot the README's recorded formalization progress from Git history."""

import argparse
import re
import subprocess
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D


ROOT = Path(__file__).resolve().parents[1]
HYBRID_LAYOUT_PROOF = "src/Tls.PqcHybrid.fst"
HYBRID_FLIGHT_MILESTONE = r"F\* verifies the native hybrid server flight under the ML-KEM primitive contract."
HYBRID_PROOF_LABELS = ("Native hybrid TLS flight proved", "Hybrid TLS layout proved")
PROGRESS = re.compile(r"\b\d{1,3}(?:\.\d+)?%\**\s+\((\d+)/(\d+) (?:milestones|modules|tests)\)")
STATUS_STYLES = {
    "🔴": ("Started", "#b32635", "o"),
    "🟠": ("In progress", "#b54b0b", "o"),
    "🟢": ("Almost done", "#15754d", "o"),
    "🏁": ("Complete", "#2857a5", "D"),
}
INK = "#192c27"
MUTED = "#516760"
PAPER = "#fcfdfb"
PQC_COLOR = "#79500e"
INVENTORY_COLOR = "#41606f"
TRUST_COLOR = "#9a3b26"
# Proof inventory entries contain the title, grep options, paths, scale, color, and unit label.
INVENTORY = (
    ("F* source lines", ["-c", "-e", ""], ["src/*.fst", "src/*.fsti"], 1000, INVENTORY_COLOR, "thousands"),
    ("Kani proof attributes", ["-c", "-E", "-e", r"^[[:space:]]*#\[kani::proof\]"], ["shell/*.rs"], 1,
     INVENTORY_COLOR, "attributes in source"),
    ("Trusted F* bindings", ["-c", "-E", "-e", r"^\s*assume\s+val\b"], ["src/*.fst", "src/*.fsti"], 1,
     TRUST_COLOR, "assume val declarations"),
)


def git(*args):
    return subprocess.run(["git", *args], cwd=ROOT, check=True, capture_output=True, text=True).stdout


def score(label, status):
    match = PROGRESS.search(status)
    if match is None:
        return None
    completed, total = match.groups()
    symbol = status.strip()[0]
    if symbol not in STATUS_STYLES:
        raise ValueError(f"Unrecognized progress status for {label}: {status.strip()}")
    return 100 * int(completed) / int(total), f"{completed}/{total}", symbol


def progress(readme):
    section = readme.partition("\n## Verification progress\n")[2].split("\n## ", 1)[0]
    rows = {}
    for line in section.splitlines():
        columns = line.split("|")
        if columns[0] or len(columns) < 3:
            continue
        _, label, status, *_ = columns
        point = score(label, status)
        if point is not None:
            label = label.strip().replace(r"\*", "*")
            if label == "C shell assurance":
                label = "Shell assurance"
            rows[label] = point
    return rows


def milestone_credits(readme):
    section = readme.partition("\n#### Milestone credits by commit\n")[2].split("\n##", 1)[0]
    credits = {}
    for line in section.splitlines():
        columns = line.split("|")
        if columns[0] or len(columns) < 5:
            continue
        _, revision, label, status, *_ = columns
        point = score(label, status)
        if point is not None:
            credits.setdefault(revision.strip().strip("`"), {})[label.strip()] = point
    return credits


def hybrid_proof_label(readme, has_layout_proof):
    if HYBRID_FLIGHT_MILESTONE in readme:
        return HYBRID_PROOF_LABELS[0]
    if has_layout_proof:
        return HYBRID_PROOF_LABELS[1]
    return None


def grep_total(revision, options, paths):
    """Sum git grep match counts at a commit, or in the working tree."""
    where = ["--untracked"] if revision == "Working tree" else [revision]
    result = subprocess.run(["git", "grep", *options, *where, "--", *paths], cwd=ROOT,
                            capture_output=True, text=True)
    if result.returncode not in (0, 1):
        raise SystemExit(result.stderr.strip())
    return sum(int(line.rsplit(":", 1)[1]) for line in result.stdout.splitlines())


def inventory(revisions):
    return [[grep_total(revision, options, paths) / scale for revision in revisions]
            for _, options, paths, scale, _, _ in INVENTORY]


def history(*, committed_only=False):
    current_readme = git("show", "HEAD:README.md") if committed_only else (ROOT / "README.md").read_text(encoding="utf-8")
    credits = milestone_credits(current_readme)
    carried = {}
    snapshots = []
    for commit in git("rev-list", "--reverse", "--first-parent", "HEAD").splitlines():
        changed = git("diff-tree", "--root", "--no-commit-id", "--name-only", "-r", commit).splitlines()
        if changed == ["docs/progress.png"]:
            continue
        files = git("ls-tree", "--name-only", commit, "--", "README.md", HYBRID_LAYOUT_PROOF).splitlines()
        readme = git("show", f"{commit}:README.md") if "README.md" in files else ""
        rows = progress(readme)
        revision = commit[:7]
        for label, point in credits.get(revision, {}).items():
            carried[label] = rows[label], point
        # Carry a credit until the committed table records a different score for that area.
        for label, (previous, credited) in list(carried.items()):
            if rows.get(label) == previous:
                rows[label] = credited
            else:
                del carried[label]
        snapshots.append((revision, rows, hybrid_proof_label(readme, HYBRID_LAYOUT_PROOF in files)))

    first_recorded = next((i for i, (_, rows, _) in enumerate(snapshots) if rows), len(snapshots))
    snapshots = snapshots[first_recorded:]
    if not committed_only:
        working_tree = progress(current_readme)
        working_pqc = hybrid_proof_label(current_readme, (ROOT / HYBRID_LAYOUT_PROOF).is_file())
        if not snapshots or (working_tree, working_pqc) != snapshots[-1][1:]:
            snapshots.append(("Working tree", working_tree, working_pqc))
    return snapshots


def draw(snapshots, output):
    if not snapshots or not snapshots[-1][1]:
        raise SystemExit("No formalization progress rows in README.md")
    latest = snapshots[-1][1]
    baseline = dict.fromkeys(latest, (0, "", "🔴"))
    revisions, rows, hybrid_proofs = zip(("0% baseline", baseline, None), *snapshots)

    figure = plt.figure(figsize=(11.3, 8.6), facecolor=PAPER)
    axis = figure.add_axes((0.085, 0.425, 0.595, 0.38))
    figure.text(0.04, 0.945, "Formalization progress", fontsize=25, weight="bold", color=INK)
    commit_count = len(snapshots) - (snapshots[-1][0] == "Working tree")
    figure.text(0.04, 0.905, f"Recorded milestone percentages across {commit_count} mainline commits",
                fontsize=12, color=MUTED)
    handles = [
        Line2D([], [], color=color, marker=marker, linestyle="none", label=name)
        for name, color, marker in STATUS_STYLES.values()
    ]
    figure.legend(handles=handles, loc="upper left", bbox_to_anchor=(0.035, 0.892),
                  frameon=False, ncols=4, fontsize=10, labelcolor=INK)

    axis.set_facecolor(PAPER)
    axis.set_ylim(-7, 107)
    axis.axhspan(0, 100, color="#f0f3f5", zorder=0)
    axis.axhline(100, color="#9ba7ad", linestyle=(0, (3, 3)), linewidth=0.9)
    for percent in (0, 25, 50, 75):
        axis.axhline(percent, color="#dde3e7", linewidth=0.8)

    hybrid_proof = next((label for label in HYBRID_PROOF_LABELS if label in hybrid_proofs), None)
    if hybrid_proof:
        milestone = hybrid_proofs.index(hybrid_proof)
        axis.axvline(milestone, color=PQC_COLOR, linestyle=(0, (3, 4)), alpha=0.5, zorder=1)
        axis.annotate(
            hybrid_proof, xy=(milestone, 1.0), xycoords=axis.get_xaxis_transform(),
            xytext=(-14, 13), textcoords="offset points", ha="right", va="bottom",
            fontsize=10, weight="bold", color=PQC_COLOR,
            arrowprops={"arrowstyle": "->", "color": PQC_COLOR, "linewidth": 1.2},
        )

    for label in latest:
        for i, (revision, snapshot) in enumerate(zip(revisions, rows)):
            point = snapshot.get(label)
            if point is None:
                continue
            percent, _, status = point
            _, color, marker = STATUS_STYLES[status]
            pending = revision == "Working tree"
            previous = rows[i - 1].get(label) if i else None
            if previous is not None:
                previous_percent, _, previous_status = previous
                style = "--" if pending else "-"
                axis.plot([i - 1, i], [previous_percent, previous_percent], linestyle=style,
                          color=STATUS_STYLES[previous_status][1], linewidth=1.8)
                axis.plot([i, i], [previous_percent, percent], linestyle=style, color=color, linewidth=1.8)
            axis.scatter(i, percent, s=25 if point != previous or pending else 14, marker=marker,
                         facecolors=PAPER if pending else color, edgecolors=color, zorder=3)

    last = len(revisions) - 1
    ordered = sorted(latest.items(), key=lambda item: item[1][0], reverse=True)
    label_y = 107
    for i, (label, (percent, fraction, status)) in enumerate(ordered):
        # Keep labels readable when several traces end at the same percentage.
        minimum = 7 * (len(ordered) - i - 1)
        label_y = max(minimum, min(percent, label_y - 7))
        _, color, _ = STATUS_STYLES[status]
        display_percent = f"{percent:.2f}".rstrip("0").rstrip(".")
        axis.annotate(
            f"{label} · {display_percent}% ({fraction})", xy=(last, percent), xytext=(1.05, label_y),
            textcoords=axis.get_yaxis_transform(), va="center", color=color, fontsize=10,
            arrowprops={"arrowstyle": "-", "color": color, "linewidth": 1, "alpha": 0.65, "relpos": (0, 0.5)},
        )

    axis.set_xlim(-0.15, len(revisions) - 0.85)
    levels = [0, 25, 50, 75, 100]
    axis.set_yticks(levels, labels=[f"{level}%" for level in levels])
    # Space the labels evenly and keep both endpoints as the history grows.
    tick_count = min(26, len(revisions))
    ticks = [round(i * (len(revisions) - 1) / (tick_count - 1)) for i in range(tick_count)]
    axis.set_xticks(ticks, labels=[revisions[i] for i in ticks], rotation=55, ha="right",
                    rotation_mode="anchor")
    axis.tick_params(axis="both", length=0, labelsize=9, colors=MUTED, pad=7)
    axis.spines[:].set_visible(False)
    axis.set_xlabel("Git history · oldest to newest", color=MUTED, fontsize=10, labelpad=12)
    draw_inventory(figure, revisions[1:])
    figure.savefig(output, dpi=150, metadata={"Software": "tools/plot_progress.py"})
    plt.close(figure)


def draw_inventory(figure, revisions):
    """Small panels of proof volume and trusted bindings at the same commits."""
    figure.text(0.04, 0.245, "Proof inventory at each charted commit", fontsize=13, weight="bold", color=INK)
    figure.text(0.04, 0.218, "Counts from the source at each commit",
                fontsize=10, color=MUTED)
    pending = revisions[-1] == "Working tree"
    for panel, (values, (title, _, _, scale, color, note)) in enumerate(zip(inventory(revisions), INVENTORY)):
        axis = figure.add_axes((0.085 + panel * 0.31, 0.045, 0.25, 0.13))
        axis.set_facecolor(PAPER)
        steps = range(len(values))
        committed = len(values) - pending
        axis.step(steps[:committed], values[:committed], where="post", color=color, linewidth=1.8)
        axis.fill_between(steps[:committed], values[:committed], step="post", color=color, alpha=0.08)
        if pending:
            axis.step(steps[-2:], values[-2:], where="post", color=color, linewidth=1.8, linestyle="--")
            axis.scatter(steps[-1], values[-1], s=18, facecolors=PAPER, edgecolors=color, zorder=3)
        first, last = values[0], values[-1]
        shown = (lambda v: f"{v:.1f}k") if scale == 1000 else (lambda v: f"{v:.0f}")
        axis.set_title(f"{title} · {shown(last)}", loc="left", fontsize=10.5, color=color, weight="bold", pad=14)
        axis.text(0, 1.03, f"{note} · from {shown(first)}", transform=axis.transAxes, fontsize=8.5, color=MUTED)
        axis.set_ylim(0, max(values) * 1.15 or 1)
        axis.set_xlim(0, len(values) - 1)
        axis.set_xticks([0, len(values) - 1], labels=["oldest", "newest"])
        axis.yaxis.set_major_locator(plt.MaxNLocator(3, integer=scale == 1))
        axis.tick_params(axis="both", length=0, labelsize=8, colors=MUTED, pad=4)
        axis.grid(axis="y", color="#dde3e7", linewidth=0.8)
        axis.spines[:].set_visible(False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--committed-only", action="store_true", help="exclude working-tree README values")
    args = parser.parse_args()
    draw(history(committed_only=args.committed_only), ROOT / "docs/progress.png")
