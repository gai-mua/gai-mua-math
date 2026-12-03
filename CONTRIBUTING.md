# Contributing

Thank you for your interest in GAI-MUA Math.

- **Bugs and questions** — open an issue with the version, the command, and the output.
- **Security** — do not open a public issue; write to the address in `SECURITY.md`.
- **Pull requests** — small, focused, with a test; the software gates (`bash tools/sw_check.sh`) must pass.
- **The trusted kernel** — changes under `lean/` are reviewed against the specification; every requirement they touch
  must stay traced.

The specification is the contract. A change that alters behaviour should name the requirement it serves.
