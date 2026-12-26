import Mathlib

open scoped BigOperators

/-- Li–Scholin–Zhang, arXiv:2612.27125v1, §5, PDF p. 10, three-qubit
two-setting claim. The written proof is cited as reference 22. -/
def wishpool_target_prop : Prop :=
  let Site := Fin 3
  let Word := Site → Fin 2
  let Cut := {S : Finset Site // S.Nonempty ∧ (Finset.univ \ S).Nonempty}
  let Block := fun S : Finset Site => {i : Site // i ∈ S}
  let BlockWord := fun S : Finset Site => Block S → Fin 2
  let restrict := fun (S : Finset Site) (a : Word) (i : Block S) => a i.1
  let box := fun S : Finset Site => BlockWord S → BlockWord S → ℝ
  let nonsignaling := fun (S : Finset Site) (r : box S) =>
    (∀ x a, 0 ≤ r x a) ∧
    (∀ x, (∑ a : BlockWord S, r x a) = 1) ∧
    (∀ (T : Finset (Block S)) (x y b : BlockWord S),
      (∀ i ∈ T, x i = y i) →
      (∑ a : BlockWord S, if T.filter (fun i => a i = b i) = T
        then r x a else 0) =
        ∑ a : BlockWord S, if T.filter (fun i => a i = b i) = T
          then r y a else 0)
  let ns2 := fun (p : Word → Word → ℝ) =>
    ∃ (count : ℕ) (weight : Fin count → ℝ) (cut : Fin count → Cut)
      (left : (h : Fin count) → box (cut h).1)
      (right : (h : Fin count) → box (Finset.univ \ (cut h).1)),
      (∀ h, 0 ≤ weight h) ∧ (∑ h : Fin count, weight h) = 1 ∧
      (∀ h, nonsignaling (cut h).1 (left h)) ∧
      (∀ h, nonsignaling (Finset.univ \ (cut h).1) (right h)) ∧
      ∀ x a, p x a = ∑ h : Fin count,
        weight h * left h (restrict (cut h).1 x) (restrict (cut h).1 a) *
          right h (restrict (Finset.univ \ (cut h).1) x)
            (restrict (Finset.univ \ (cut h).1) a)
  ∀ (ψ : Word → ℂ),
    (∑ a : Word, Complex.normSq (ψ a)) = 1 →
    (∀ c : Cut, ¬ ∃ (u : BlockWord c.1 → ℂ)
        (v : BlockWord (Finset.univ \ c.1) → ℂ),
        ∀ a, ψ a = u (restrict c.1 a) * v (restrict (Finset.univ \ c.1) a)) →
    ∃ basis : Site → Fin 2 → Fin 2 → Fin 2 → ℂ,
      (∀ i x a b,
        (∑ j : Fin 2, star (basis i x a j) * basis i x b j) =
          (if a = b then (1 : ℂ) else 0)) ∧
      ¬ ns2 (fun x a =>
        Complex.normSq (∑ j : Word,
          (∏ i : Site, star (basis i (x i) (a i) (j i))) * ψ j))
