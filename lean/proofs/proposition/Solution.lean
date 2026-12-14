-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S1.Words.Complexity.ThueMorseReducedAbelianEven

open private CampbellCurrieRampersadEq11.alternations CampbellCurrieRampersadEq11.runs
  CampbellCurrieRampersadEq11.reducedParikhOf from Target
open private D5.S1.Words.Complexity.alternations D5.S1.Words.Complexity.runs
  D5.S1.Words.Complexity.reducedParikhOf
  from D5.S1.Words.Complexity.ThueMorseReducedAbelianOdd

private theorem thueMorse_eq_upstream (n : Nat) :
    CampbellCurrieRampersadEq11.thueMorse n = D5.S1.Words.Complexity.thueMorse n :=
  rfl

private theorem transition_eq_upstream (start : Nat) :
    CampbellCurrieRampersadEq11.transition start = D5.S1.Words.Complexity.transition start := by
  unfold CampbellCurrieRampersadEq11.transition D5.S1.Words.Complexity.transition
  by_cases h : D5.S1.Words.Complexity.thueMorse start =
      D5.S1.Words.Complexity.thueMorse (start + 1)
  · have hTarget : CampbellCurrieRampersadEq11.thueMorse start =
        CampbellCurrieRampersadEq11.thueMorse (start + 1) := by
      simpa only [thueMorse_eq_upstream] using h
    simp only [if_pos hTarget, if_pos h]
  · have hTarget : CampbellCurrieRampersadEq11.thueMorse start ≠
        CampbellCurrieRampersadEq11.thueMorse (start + 1) := by
      simpa only [thueMorse_eq_upstream] using h
    simp only [if_neg hTarget, if_neg h]

private theorem alternations_eq_upstream (edges start : Nat) :
    CampbellCurrieRampersadEq11.alternations edges start =
      D5.S1.Words.Complexity.alternations edges start := by
  induction edges generalizing start with
  | zero =>
      simp only [CampbellCurrieRampersadEq11.alternations, D5.S1.Words.Complexity.alternations]
  | succ edges ih =>
      simp only [CampbellCurrieRampersadEq11.alternations, D5.S1.Words.Complexity.alternations,
        transition_eq_upstream, ih]

private theorem runs_eq_upstream (length start : Nat) :
    CampbellCurrieRampersadEq11.runs length start = D5.S1.Words.Complexity.runs length start := by
  simp only [CampbellCurrieRampersadEq11.runs, D5.S1.Words.Complexity.runs,
    alternations_eq_upstream]

private theorem target_reducedParikh_eq_parikh_runCompress (length start : Nat) :
    CampbellCurrieRampersadEq11.reducedParikh length start =
      D5.S1.Words.Complexity.parikh
        (D5.S1.Words.Complexity.runCompress (D5.S1.Words.Complexity.factor length start)) := by
  calc
    CampbellCurrieRampersadEq11.reducedParikh length start =
        D5.S1.Words.Complexity.reducedParikh length start := by
      simp only [CampbellCurrieRampersadEq11.reducedParikh, D5.S1.Words.Complexity.reducedParikh,
        CampbellCurrieRampersadEq11.reducedParikhOf, D5.S1.Words.Complexity.reducedParikhOf,
        runs_eq_upstream, thueMorse_eq_upstream]
    _ = _ := D5.S1.Words.Complexity.reducedParikh_eq_parikh_runCompress length start

private theorem reducedAbelianClasses_eq_upstream (length : Nat) :
    CampbellCurrieRampersadEq11.reducedAbelianClasses length =
      D5.S1.Words.Complexity.reducedAbelianClasses length := by
  classical
  apply Finset.ext
  intro parikh
  simp only [CampbellCurrieRampersadEq11.reducedAbelianClasses,
    D5.S1.Words.Complexity.reducedAbelianClasses, Finset.mem_filter,
    target_reducedParikh_eq_parikh_runCompress,
    D5.S1.Words.Complexity.reducedParikh_eq_parikh_runCompress]

private theorem complexity_eq_upstream (length : Nat) :
    CampbellCurrieRampersadEq11.R length = D5.S1.Words.Complexity.R length := by
  simp only [CampbellCurrieRampersadEq11.R, D5.S1.Words.Complexity.R,
    reducedAbelianClasses_eq_upstream]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n hn
  have hEven := D5.S1.Words.Complexity.reducedAbelianComplexity_even_difference n hn
  by_cases h : D5.S1.Words.Complexity.thueMorse n =
      D5.S1.Words.Complexity.thueMorse (3 * n)
  · have hTarget : CampbellCurrieRampersadEq11.thueMorse n =
        CampbellCurrieRampersadEq11.thueMorse (3 * n) := by
      simpa only [thueMorse_eq_upstream] using h
    rw [if_pos hTarget]
    simpa only [complexity_eq_upstream, if_pos h] using hEven
  · have hTarget : CampbellCurrieRampersadEq11.thueMorse n ≠
        CampbellCurrieRampersadEq11.thueMorse (3 * n) := by
      simpa only [thueMorse_eq_upstream] using h
    rw [if_neg hTarget]
    simpa only [complexity_eq_upstream, if_neg h] using hEven
