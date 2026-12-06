import Comparison
import LeanChecker

example : ¬ Spread.conjecture_one_one := NikodymComparison.refute_conjecture_one_one

open Lean in
run_cmd do
  let names := [`NikodymComparison.strong_agrees, `NikodymComparison.weak_agrees,
    `NikodymComparison.prime_counterexamples, `NikodymComparison.refute_conjecture_one_one]
  for name in names do
    let axioms ← collectAxioms name
    logInfo m!"{name}: {axioms}"
    for ax in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{name} depends on forbidden axiom {ax}"

#eval replayFromImports `Comparison
