import Mathlib

open scoped BigOperators

/- Qi, Cui and Xu, arXiv:2607.07071v4, Definitions 1–4 and Open Problem 2. -/
private abbrev Cell (m n : ℕ) := Fin m × Fin n
private abbrev TwoEdge (m n : ℕ) := Cell m n × Cell m n

private abbrev Configuration (m n : ℕ) := Finset (Cell m n) × Finset (TwoEdge m n)

private def halves {m n : ℕ} (e : TwoEdge m n) : Finset (Cell m n) := {e.1, e.2}
private def opposite {m n : ℕ} (e : TwoEdge m n) : Finset (Cell m n) :=
  {(e.1.1, e.2.2), (e.2.1, e.1.2)}
private def nondegenerate {m n : ℕ} (e : TwoEdge m n) : Prop :=
  e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2
private def occupied {m n : ℕ} (G : Configuration m n) (c : Cell m n) : Prop :=
  c ∈ G.1 ∨ ∃ e ∈ G.2, c ∈ halves e

private def simplicity {m n : ℕ} (G : Configuration m n) : Prop :=
  (∀ e ∈ G.2, e.1 ≠ e.2 ∧ Disjoint (halves e) G.1) ∧
    ∀ e ∈ G.2, ∀ f ∈ G.2, e ≠ f → Disjoint (halves e) (halves f)

private def W1 {m n : ℕ} (G : Configuration m n) : Prop :=
  ∀ i k : Fin m, ∀ j l : Fin n, i ≠ k → j ≠ l →
    ¬ ((i,j) ∈ G.1 ∧ (i,l) ∈ G.1 ∧ (k,j) ∈ G.1 ∧ (k,l) ∈ G.1)

private def complementary {m n : ℕ} (e f : TwoEdge m n) : Prop :=
  nondegenerate e ∧ nondegenerate f ∧ halves f = opposite e

private def dependency {m n : ℕ} (G : Configuration m n) (e f : TwoEdge m n) : Prop :=
  e ∈ G.2 ∧ f ∈ G.2 ∧ nondegenerate e ∧ nondegenerate f ∧ e ≠ f ∧
    (∀ c ∈ opposite e, occupied G c) ∧ ∃ c ∈ halves f, c ∈ opposite e

private noncomputable def next {k : ℕ} (i : Fin k) : Fin k :=
  finRotate k i

private def hasDependencyCycle {m n : ℕ} (G : Configuration m n) (k : ℕ) : Prop :=
  2 ≤ k ∧ ∃ e : Fin k → TwoEdge m n, Function.Injective e ∧
    ∀ i : Fin k, dependency G (e i) (e (next i))

private def W2prime {m n : ℕ} (G : Configuration m n) : Prop :=
  ∀ e ∈ G.2, nondegenerate e → ¬ ∀ c ∈ opposite e, c ∈ G.1

private def vertexDisjoint {m n : ℕ} (A B : Finset (Cell m n)) : Prop :=
  Disjoint (A.image Prod.fst) (B.image Prod.fst) ∧
    Disjoint (A.image Prod.snd) (B.image Prod.snd)

private def oppositeBetween {m n : ℕ} (A B : Finset (Cell m n)) : Finset (Cell m n) :=
  (A.image Prod.fst).product (B.image Prod.snd) ∪
    (B.image Prod.fst).product (A.image Prod.snd)

private def W3 {m n : ℕ} (G : Configuration m n) : Prop :=
  (∀ c ∈ G.1, ∀ e ∈ G.2, vertexDisjoint {c} (halves e) →
    ∃ q ∈ oppositeBetween {c} (halves e), ¬ occupied G q) ∧
  (∀ e ∈ G.2, ∀ f ∈ G.2, e ≠ f → vertexDisjoint (halves e) (halves f) →
    ∃ q ∈ oppositeBetween (halves e) (halves f), ¬ occupied G q)

private def displayedLength {m n : ℕ} (G : Configuration m n) : ℕ := G.1.card + G.2.card

private noncomputable def form {m n : ℕ} (G : Configuration m n) (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  (∑ c ∈ G.1, (x c.1 * y c.2)^2) +
    ∑ e ∈ G.2, (x e.1.1 * y e.1.2 + x e.2.1 * y e.2.2)^2

private def hasSOS {m n : ℕ} (P : (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (r : ℕ) : Prop :=
  ∃ f : Fin r → ((Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ),
    ∀ (x : Fin m → ℝ) (y : Fin n → ℝ), P x y = ∑ a : Fin r, (f a x y)^2

private def irreducible {m n : ℕ} (G : Configuration m n) : Prop :=
  hasSOS (form G) (displayedLength G) ∧
    ∀ r : ℕ, hasSOS (form G) r → displayedLength G ≤ r

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∃ (m n : ℕ) (G : Configuration m n),
      2 ≤ n ∧ n ≤ m ∧ G.1.Nonempty ∧ simplicity G ∧ W1 G ∧ W2prime G ∧ W3 G ∧
      (∀ e ∈ G.2, ∀ f ∈ G.2, ¬ complementary e f) ∧
      hasDependencyCycle G k ∧ irreducible G
