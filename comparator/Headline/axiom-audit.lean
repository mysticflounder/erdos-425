import Headline.Solution

/-
Axioms of every theorem listed in `config.json`. Each report must be a subset of
{propext, Classical.choice, Quot.sound}.

Run: lake env lean comparator/Headline/axiom-audit.lean
-/

#print axioms Headline.erdos_425
#print axioms Headline.erdos_425_liminf
#print axioms Headline.band_principle
