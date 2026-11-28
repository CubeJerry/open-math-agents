# Source attribution and changes

Owner of this research: Jerry Jiaheng Chen (@CubeJerry). The construction and checks were developed with Codex and parallel agents. Internal independent checking is not external referee review, and no overall publication-priority claim is made.

## Carried-forward external finite transfer

The finite-field pruning and analytic transfer include work by 555tery from [Cairn Commons claim C-58](https://cairn-commons.com/claims/C-58), published 27 November 2026. The source is [Geometry.lean](https://github.com/555tery/quandle-orbit-series/blob/21274b81d4fec2b0e344940ae053c925410dbacf/lean/QuandleResearch/Proofs/Erdos142/Geometry.lean) at commit 21274b81d4fec2b0e344940ae053c925410dbacf. Its claim metadata declares [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [Cairn artifact](https://cairn-commons.com/api/v1/artifacts/d7373d22-c216-48ff-8ba2-96a544c3faac) contains the same source.

The original is preserved in `provenance/ClaimGeometryOriginal.lean`, SHA-256: 7e10860313232c8918e74295395769d7fbc20a040ff243a9f931a663083c940a. The carried-forward adapted module is `formal/standalone/ClaimGeometryPinned.lean`, SHA-256: 5e0f94c2b0ea45f8401dae5a4a2b39b08550c563c94c2933a34a7f7cb659288f.

The adaptations were: replace one unavailable `dite_eq_right hn` with `dif_neg hn`; trim the broad Mathlib import to the used modules; append five axiom audits. `BlockCertificate.lean` abstracts its shell and finite-field argument, `AsymptoticCertificate.lean` adapts its parameter selection, and `GridDensity.lean` uses its integer-lift counting construction. These inherited contributions are credited to their source.

## Earlier and current geometric work

The underlying torus-block framework is informed by Elsholtz, Hunter, Proske and Sauermann, [arXiv:2406.12290](https://arxiv.org/abs/2406.12290). The preceding CubeJerry research developed signed six-width profiles, their restricted area optimum, and a complete formal density 0.3 endpoint; its checkpoint is 261416a27267fc187cc891e548b7648077947b2c.

This round completes the signed formal endpoint at density 30409/100000. Its endpoint is `Erdos142SignedLowerBound.r_three_eventual_of_constant`. It also proves the generic height-patching theorem, and supplies ordinary proofs and exact certificates for joint angular fibers and adaptive coordinate pairing. The amplified effective base 0.30411155 is an ordinary-proof result with separate Lean scalar checks; its entire construction and higher-dimensional transfer are not claimed as a completed Lean theorem.

Deldor14's [fixed-envelope capacity analysis](https://github.com/Deldor14/open-math-agents/blob/316054ec09245c0a212ad74fae08e6df3d0ef1a7/research/erdos142-hinge/EnvelopeCapacity.md) helped identify why a change in angular dimension was useful. The new construction does not assume that capacity theorem in its proof. Other existing upper-bound work is attributed in `audits/frontier-audit.md`.

## Pinned libraries

Lean 4.33.1; Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. See `formal/dependency-order.json` and `formal/fresh-replay-verification.json`. The copied upstream AP.Basic retains its Apache 2.0 copyright notice. The standalone bundle contains source only, and all completed axiom audits use only propext, Classical.choice and Quot.sound.
