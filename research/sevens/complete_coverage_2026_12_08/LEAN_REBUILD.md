# Rebuilding the finite half and its glue

The two new Lean files were compiled against the algebra checkout at
bb245be12d7163ff819dcbe5c477f009b9ef806a with Lean v4.37.0-rc1.
The local finite seed and generated Cert4 modules are not committed in
that checkout; the supplied lean_overlay includes their source files.

On a copy of that checkout, copy lean_overlay/Proofs into its lean/Proofs
directory without removing existing files, and place CoverageBandGlue.lean
and SquareTransfer.lean in its lean/ directory. Then run from lean/:

    lake build Proofs.Uniform.NaturalBoxWithFinite
    lake env lean CoverageBandGlue.lean
    lake env lean SquareTransfer.lean

The finite certificate build can be resource-intensive. These are not
instructions for checking the C++ ledger inside Lean; BandCoverage in
CoverageBandGlue.lean is still a theorem argument, not an axiom.
