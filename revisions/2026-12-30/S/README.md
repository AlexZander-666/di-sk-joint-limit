# A joint limit for eight initial runs on di-sk trees

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology

This supplement keeps the 49 Lean modules of the original manuscript and adds 32 modules. The earlier paper already proves the joint limit. The present checks include the restart argument, the local limit proof and a calculation of the mass at (1,1,0,0,0,0,1,1). The probability is −4 + 91√2/32. The earlier evaluator and the proofs are independent implementations. The results do not require trusting the Python evaluator.

## Reading the files

The main statement is P306.JointClaim in src/Theorem.lean. The final proof is P306.joint_limit. See claims.tsv for the correspondence between the revised paper and the proof. The paper is identified by its digests in reference.json. The earlier paper and software remain in their original directories. Section references in three comments follow the earlier paper. In the revision, the restart in Renewal corresponds to Section 6, the summary rule in Shape to Sections 1 and 7.3 and the certificate in Cert to Section 7.5.

The local limit argument uses a common truncation depth chosen before the event. The check for P306.Revision.Citation.common_depth excludes reliance on the quantitative total variation bound. The external literature and priority claims are outside the Lean verification.

## Rebuilding

Use Linux aarch64, Python 3.12, Git, GNU coreutils and Lean 4.33.1. Supply the toolchain bin directory and the directory of the nine dependency checkouts at the revisions in src/lake-manifest.json. Build external dependencies separately. This check requires the reference binary and external object digests in pins.log. Start from a clean copy of this directory and use a fresh output path outside the source, dependencies and toolchain.

    python3 -IB replay.py /path/to/new-output /path/to/packages /path/to/toolchain/bin

The runner checks the inputs, compiles each of the 81 modules in dependency order and runs leanchecker for each one. Five audit entries are rechecked. The declaration audit reads the types and transitive axioms of 1,011 named declarations. It also checks the project dependencies printed by IntegratedAudit for the other 80 modules and compares eight dependency closures. The same generated equation may occur in more than one module. The audit retains each occurrence. The external libraries are prebuilt inputs.

Bowen Zuo provided the ideas, decisions and methods. Xiaojuan Luo supervised the research direction. OpenAI Codex assisted with arguments, programming, formalisation, verification and documentation. The original software is distributed under the Apache License 2.0.
