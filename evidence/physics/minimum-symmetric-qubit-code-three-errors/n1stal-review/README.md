# Minimum 37 qubits for a fully permutation-invariant code correcting three errors

**Computer-assisted mathematical proof, not a Lean proof.** The exact target is [minimum-symmetric-qubit-code-three-errors](https://lefttosolve.com/physics/p/minimum-symmetric-qubit-code-three-errors) (the (t=3) case of Bond et al., [arXiv:2603.10981](https://arxiv.org/abs/2603.10981), Conjecture 3.1).

For arbitrary complex encoding vectors that are fixed by physical permutations and satisfy the Knill–Laflamme scalar compression condition for every Pauli string of weight at most six, our certificate excludes each length below 37 and proves existence at 37. Earlier numerical 37-qubit constructions are credited; the new lower bound is the principal claim. The four-copy proof does not impose a reality or time-reversal ansatz.

## Download and replay

The adjacent `PI37-three-error-symmetric-code-certificate.zip.b85` is the complete 22-file source archive, encoded as Base85 solely for storage as a text file. Decode locally:

```python
import base64, hashlib, pathlib
p = pathlib.Path("PI37-three-error-symmetric-code-certificate.zip.b85")
b = base64.b85decode(p.read_bytes())
assert len(b) == 116729
assert hashlib.sha256(b).hexdigest() == "809e0a064ae6dc65a14d4d0f9142d444bb74baa4b2f9051886c9311374f75393"
pathlib.Path("PI37-three-error-symmetric-code-certificate.zip").write_bytes(b)
```

Extract the ZIP and follow its README. Exact rational tests cover (n=13,ldots,32), integer Sylvester tests cover (n=33,34), directed fourth-copy dual certificates cover (n=35,36), and a rational Banach contraction establishes existence at 37. The case (nle12) follows from the quantum Singleton bound (or a decoupling/rank argument). The final directed dual margins for 35 and 36 are respectively greater than (3.0cdot10^{-7}) and (6.0cdot10^{-8}). The package includes detailed derivations, exact verification scripts and sector values, and instructions for regenerating and losslessly archiving fixed probes.

The verifiers' mathematical argument and exact computations were independently checked by several AI agents. No external human peer review, native Lean proof, or LTS acceptance is claimed. The numerical optimizer is a generator of candidate witness data, not a premise of the verification argument.

Research conducted with AI assistance under Jaime Nistal’s direction. Submitted for mathematical review and advice on the appropriate verification contract, not as a checked Lean submission.
