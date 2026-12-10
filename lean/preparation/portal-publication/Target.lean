import Mathlib

/-- The parity of the binary digits at a zero-based index. -/
def CampbellCurrieRampersadEq11.thueMorse : Nat -> Bool :=
  Nat.binaryRec false fun bit _ parity => bit != parity

def CampbellCurrieRampersadEq11.transition (start : Nat) : Nat :=
  if CampbellCurrieRampersadEq11.thueMorse start = CampbellCurrieRampersadEq11.thueMorse (start + 1) then 0 else 1

private def CampbellCurrieRampersadEq11.alternations : Nat -> Nat -> Nat
  | 0, _ => 0
  | edgeCount + 1, start => CampbellCurrieRampersadEq11.transition start + CampbellCurrieRampersadEq11.alternations edgeCount (start + 1)

/-- For a nonempty factor, its run count is one plus its number of adjacent changes. -/
private def CampbellCurrieRampersadEq11.runs (length start : Nat) : Nat :=
  if length = 0 then 0 else CampbellCurrieRampersadEq11.alternations (length - 1) start + 1

/-- The counts of zeros and ones after each maximal run of identical letters is replaced by one letter. -/
private def CampbellCurrieRampersadEq11.reducedParikhOf (runCount : Nat) (initial : Bool) : Nat × Nat :=
  if initial then (runCount / 2, runCount - runCount / 2)
  else (runCount - runCount / 2, runCount / 2)

def CampbellCurrieRampersadEq11.reducedParikh (length start : Nat) : Nat × Nat :=
  CampbellCurrieRampersadEq11.reducedParikhOf (CampbellCurrieRampersadEq11.runs length start) (CampbellCurrieRampersadEq11.thueMorse start)

/-- Distinct count pairs for contiguous factors of the given length over all natural starts. -/
noncomputable def CampbellCurrieRampersadEq11.reducedAbelianClasses (length : Nat) : Finset (Nat × Nat) := by
  classical
  exact ((Finset.range (length + 1)).product (Finset.range (length + 1))).filter
    fun parikh => ∃ start, CampbellCurrieRampersadEq11.reducedParikh length start = parikh

noncomputable def CampbellCurrieRampersadEq11.R (length : Nat) : Nat :=
  (CampbellCurrieRampersadEq11.reducedAbelianClasses length).card

/-- The magnitude conjecture in equation (11) for positive n. -/
def wishpool_target_prop : Prop :=
  ∀ (n : Nat), 0 < n →
    ((CampbellCurrieRampersadEq11.R (4 * n + 2) : Int) - CampbellCurrieRampersadEq11.R (4 * n)).natAbs =
      if CampbellCurrieRampersadEq11.thueMorse n = CampbellCurrieRampersadEq11.thueMorse (3 * n) then 0 else 1
