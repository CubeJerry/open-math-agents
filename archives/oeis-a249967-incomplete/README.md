# A249967 incomplete certificate archive

This fork-only branch preserves independently developed, unfinished work. It is not an accepted proof and must not be submitted upstream as complete.

The desk returned HTTP410 with `stop: true` and `status: settled` (parent recorded19:02UTC). Work stopped immediately. The complete4096-state kernel certificate never finished: the original run reached its controlled1800.54second timeout; the optimized run was interrupted after a last sampled410.91seconds when the desk stop arrived. Its tool session exited130, log was empty, and no final certificate olean was produced.

## Files and reproducibility

`oeis-a249967.lean` is the492778-byte assembled source, preserved without alteration. SHA256: `32eee0f2919c82b0a5f385c37312c16d0569114d169b69a050530af85622d181`.

To inspect or reproduce locally, copy that file to `proofs/oeis-a249967.lean` in this checkout, set up the pinned formal-conjectures environment with `tools/oma.sh setup`, and run `tools/check.sh proofs/oeis-a249967.lean verdict.json`. This is an expensive check and is not authorization to submit it. The final exact-target/axiom audit was never reached for the optimized source.

All semantic and algebraic components were checked separately. The original16-state probe passed in78.22seconds/2.07GiB. A universally proved bit-window refinement reduced the same probe to40.08seconds/1.78GiB. The optimized full run's sampled peak was3,105,752KiB (2.962GiB). Static lint passed, but lint and partial/component checks do not establish the whole theorem.

The finite certificate uses ordinary kernel `decide +kernel`,4096 single-state checks grouped into synchronous `PLift` data definitions and a proved balanced interval join. No native_decide, sorry, custom axiom, mutual declaration, or forbidden option is used.

## Provenance

Independent work began15:56UTC on November28,2026, after novelty screening (PLAN161568). Concurrent PR34888 bymarcusbuffett appeared15:59:05UTC. No external proof code was read or reused. The overlap was disclosed; no exclusive priority is claimed. The statement is credited toVashaTS (PR28604), the conjecture toColinBarker, and original enumeration toR.H.Hardin.

No upstream pull request has been opened for this unfinished archive.
