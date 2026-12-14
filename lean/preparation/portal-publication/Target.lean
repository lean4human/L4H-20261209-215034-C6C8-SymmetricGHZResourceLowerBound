import Mathlib

/-
The definitions follow TrureTuring's SymmetricGHZResourceLowerBound at
0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5.
-/

open scoped BigOperators

/-- The integer sum of all subset parities of size `i`. -/
noncomputable def SymmetricGHZResource.layer (n i : ℕ) (x : Fin n → Bool) : ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = i),
    (if Odd ((S.filter (fun l => x l = true)).card) then (1 : ℤ) else 0)

/-- The sum modulo two of all squarefree monomials of degree `k`. -/
noncomputable def SymmetricGHZResource.csf (n k : ℕ) (x : Fin n → Bool) : ℤ :=
  (((Finset.univ : Finset (Finset (Fin n))).filter
    (fun S => S.card = k ∧ ∀ l ∈ S, x l = true)).card : ℤ) % 2

/-- A symmetric assignment with a real coefficient for each selected layer. -/
def SymmetricGHZResource.ComputesSym (n k : ℕ) (T : Finset ℕ) (a : ℕ → ℝ) : Prop :=
  (∀ i ∈ T, 1 ≤ i ∧ i ≤ n) ∧ ∀ x : Fin n → Bool, ∃ z : ℤ,
    (∑ i ∈ T, a i * (SymmetricGHZResource.layer n i x : ℝ)) = z ∧
      z % 2 = SymmetricGHZResource.csf n k x

/-- One qubit for each parity basis of each selected size. -/
def SymmetricGHZResource.qubits (n : ℕ) (T : Finset ℕ) : ℕ :=
  ∑ i ∈ T, n.choose i

/-- De Oliveira–Barbosa–Galvão Conjecture 2. -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ (T : Finset ℕ) (a : ℕ → ℝ),
      SymmetricGHZResource.ComputesSym n k T a →
        c * (n : ℝ) ^ (((k / 2 : ℕ) : ℤ) - 1) ≤ (SymmetricGHZResource.qubits n T : ℝ)
