package main

import (
	"bytes"
	"crypto/tls"
	"crypto/x509"
	"fmt"
	"io"
	"log"
	"net/http"
	"os"
	"time"
)

func checkHybridHTTP(address, certFile string) error {
	certPEM, err := os.ReadFile(certFile)
	if err != nil {
		return err
	}
	roots := x509.NewCertPool()
	if !roots.AppendCertsFromPEM(certPEM) {
		return fmt.Errorf("could not load TLS trust root from %s", certFile)
	}

	transport := &http.Transport{TLSClientConfig: &tls.Config{
		RootCAs:          roots,
		ServerName:       "localhost",
		MinVersion:       tls.VersionTLS13,
		CurvePreferences: []tls.CurveID{tls.X25519MLKEM768},
		NextProtos:       []string{"http/1.1"},
	}}
	defer transport.CloseIdleConnections()
	client := &http.Client{Transport: transport, Timeout: 5 * time.Second}
	response, err := client.Get("https://" + address + "/")
	if err != nil {
		return err
	}
	defer response.Body.Close()
	if response.StatusCode != http.StatusOK {
		return fmt.Errorf("expected HTTP 200, got %s", response.Status)
	}
	if response.TLS.Version != tls.VersionTLS13 || response.TLS.NegotiatedProtocol != "http/1.1" {
		return fmt.Errorf("unexpected TLS version %x or ALPN %q", response.TLS.Version, response.TLS.NegotiatedProtocol)
	}
	body, err := io.ReadAll(response.Body)
	if err != nil {
		return err
	}
	if !bytes.Contains(body, []byte("<h1>hello</h1>")) {
		return fmt.Errorf("unexpected HTTP response body %q", body)
	}
	return nil
}

func main() {
	log.SetFlags(0)
	if len(os.Args) != 3 {
		log.Fatal("usage: pqc-client <address> <certificate.pem>")
	}
	if err := checkHybridHTTP(os.Args[1], os.Args[2]); err != nil {
		log.Fatalf("Go X25519MLKEM768: %v", err)
	}
	fmt.Println("Go X25519MLKEM768 served HTTP over verified TLS 1.3")
}
