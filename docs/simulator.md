# Simulator

## Who wants this

Anyone who cannot review Lean and can review a machine by playing it. The page below is built from `lean/Tally/Channel.lean` and `ChannelGoals.lean` alone: the step function is transcribed, every theorem is a lamp, every story on this site is a scenario, and a corpus of traces produced by the Lean itself is embedded by hash so the transcription cannot drift.

## Play

<iframe src="simulator/tally.html" title="tally simulator" style="width:100%;height:80vh;border:1px solid var(--md-default-fg-color--lightest);border-radius:4px"></iframe>

Open it full-page at [simulator/tally.html](simulator/tally.html). Pick a story, step through its trunk, switch to a fork; the lamps name the theorems each step exhibited and the refusal name when a step is refused.

## What the lamps mean

A lamp lists the Lean theorems a step instantiated non-vacuously. A refused step shows its refusal name, reconciled to the guard in `stepFn` that refused it. A lamp that reports `threw` is a defect of the page, never of the machine.

## What the page proves, and what it does not

It shows the machine the Lean defines, on the stories the design was ruled on, with the Lean's own traces as the oracle. It does not audit the transcription — that is a separate seat — and it does not establish that the Lean matches the operator's intent; only playing it does.
