# Full local CI — mirrors .github/workflows/ci.yml exactly
ci: lean-build simulator-gates simulator-selftest docs-gate build-docs

# Build the Lean model and theorem surface
lean-build:
    cd lean && lake build

# Axiom receipt for every theorem (clean build: fresh .lake)
lean-axioms:
    cd lean && rm -rf .lake && lake build && lake env lean Tally/Axioms.lean

# Presentation gate: stories, diagrams, no index labels, fresh speech
docs-gate:
    python3 tools/check_presentation.py \
      --front docs/index.md \
      --register docs/design/decisions.md \
      --register docs/design/theorems.md \
      docs

# Build the docs site
build-docs:
    mkdocs build --strict

# Serve the docs site locally
serve-docs:
    mkdocs serve

# Regenerate speech skeletons for every page (then curate and stamp)
speech:
    mkdocs-speech docs

# Stamp curated speech companions to the pages they were written from
stamp-speech:
    python3 tools/stamp_speech.py docs

# Simulator gates: stories, clause ties, exact Nat, page smoke; Lean corpus parity; build drift
simulator-gates:
    node simulator/tally-scenario-gate.mjs
    node simulator/tally-trace-gate.mjs
    node simulator/tally-build.mjs --check

# Every simulator gate seen red for its reason (seeded mutants)
simulator-selftest:
    node simulator/tally-scenario-gate.mjs --selftest
    node simulator/tally-trace-gate.mjs --selftest

# Regenerate the Lean corpus and the page after a Lean, driver or scenario change
simulator-update:
    node simulator/tally-trace-gate.mjs --update
    node simulator/tally-build.mjs
