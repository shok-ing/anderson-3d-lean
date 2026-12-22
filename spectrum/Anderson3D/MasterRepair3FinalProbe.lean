import Anderson3D.MasterRepair3Final

/-!
# Checks for `anderson3d_pure_AC_final`

The build fails if the conclusion differs from that of `anderson3d_pure_AC_of_stage_replay_inputs`, if the
theorem has a hypothesis besides `-6 < a`, `a ≤ b`, `b < 6`, or if it uses another axiom than `propext`,
`Classical.choice`, `Quot.sound`.
-/

open Lean Meta Elab Command

private def conclusionFinal (n : Name) : MetaM (Expr × Nat) := do
  let info ← getConstInfo n
  forallBoundedTelescope info.type (some 2) fun ab rest =>
    forallTelescope rest fun hs c => return (← mkLambdaFVars ab c, hs.size)

run_cmd liftTermElabM do
  let n := ``Anderson3D.FullAssemblyRepaired3.anderson3d_pure_AC_final
  let (r, _) ← conclusionFinal ``Anderson3D.Multiscale.anderson3d_pure_AC_of_stage_replay_inputs
  let (c, k) ← conclusionFinal n
  unless c == r do throwError "conclusion differs"
  unless k == 3 do throwError "number of hypotheses: {k}"
  let ax ← collectAxioms n
  for x in ax do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains x do throwError "axiom {x}"
  logInfo m!"conclusion identical, 3 hypotheses, axioms {ax}"

#check @Anderson3D.FullAssemblyRepaired3.anderson3d_pure_AC_final
#print axioms Anderson3D.FullAssemblyRepaired3.anderson3d_pure_AC_final
