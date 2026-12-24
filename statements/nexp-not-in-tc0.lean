import Mathlib

/-!
# Does NEXP have a language outside TC0?

Source: https://doi.org/10.1137/20M1321231
Credit: @nlhoahiep

Question, as the problem states it: "Is there a language in NEXP that has no polynomial-size
constant-depth circuit family over AND, OR, NOT and MAJORITY gates?"

Conventions:
* Languages are sets of bit strings. `NEXP` is used in its witness form: `L ∈ NEXP` when there is a
  polynomial `p`, a deterministic machine and a time bound `2^{p(n)}` such that `x ∈ L` exactly when
  some witness of length at most `2^{p(|x|)}` makes the machine accept `⟨x, w⟩` within `2^{p(|x|)}`
  steps. This is the standard equivalent of a nondeterministic machine running in exponential time
  (guess the computation, then check it), and the machine is Mathlib's `FinTM2`, run with
  `TM2OutputsInTime` so that the number of steps is explicit; `pair` is a self-delimiting pairing.
* A `TC0` circuit on `n` inputs is a list of gates; gate `i` has a kind — `0` AND, `1` OR, `2` NOT,
  `3` MAJORITY — and a list of earlier value indices (unbounded fan-in for `0`, `1`, `3`; `NOT`
  takes the first). Value `j < n` is the `j`-th input bit, value `n + i` the output of gate `i`; the
  circuit's output is its last gate. MAJORITY is `1` when at least half of its inputs are `1`.
  Depth is the longest chain of gates, size the number of gates.
* `L` has polynomial-size constant-depth circuits when, for constants `d` and `c` and every `n`,
  some circuit of depth at most `d` and size at most `n^c + c` decides `L` on all `n`-bit inputs
  (the family is not required to be uniform).

`main` states the positive answer (a language of NEXP outside TC0). Its negation is the negative
answer.
-/

namespace OMA.S_nexp_not_in_tc0

open Turing

/-- Languages are sets of bit strings. -/
abbrev Lang := List Bool → Prop

/-- The self-delimiting pairing `⟨x, w⟩`: `x` doubled, then `01`, then `w`. -/
def pair (x w : List Bool) : List Bool :=
  (x.flatMap fun b => [b, b]) ++ [false, true] ++ w

/-- The machine accepts `z` within `t` steps, i.e. outputs `[true]`. -/
def AcceptsIn (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool) (e' : M.Γ M.k₁ ≃ Bool) (z : List Bool) (t : ℕ) :
    Prop :=
  Nonempty (TM2OutputsInTime M (z.map e.invFun) (some ([true].map e'.invFun)) t)

/-- `L ∈ NEXP`, in witness form. -/
def InNEXP (L : Lang) : Prop :=
  ∃ (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool) (e' : M.Γ M.k₁ ≃ Bool) (p : Polynomial ℕ),
    (∀ k, Finite (M.Γ k)) ∧
    ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ 2 ^ p.eval x.length ∧
      AcceptsIn M e e' (pair x w) (2 ^ p.eval x.length)

/-- A constant-depth circuit over AND, OR, NOT, MAJORITY: the gates, each a kind (`0` AND, `1` OR,
`2` NOT, `3` MAJORITY) and a list of earlier value indices. -/
abbrev Circuit := List (Fin 4 × List ℕ)

/-- The value of index `j` on the input `x` of length `n`. -/
def val (n : ℕ) (C : Circuit) (x : List Bool) : ℕ → Bool
  | j =>
    if j < n then x.getD j false
    else
      match C[j - n]? with
      | none => false
      | some (k, args) =>
        if h : ∀ a ∈ args, a < j then
          let vs := args.attach.map fun a => val n C x a.1
          if k = 0 then vs.all id
          else if k = 1 then vs.any id
          else if k = 2 then !(vs.headD false)
          else decide (vs.length ≤ 2 * (vs.filter id).length)
        else false
  termination_by j => j
  decreasing_by exact h _ a.2

/-- The depth of a gate: the longest chain of gates below it. -/
def depthAt (n : ℕ) (C : Circuit) : ℕ → ℕ
  | j =>
    if j < n then 0
    else
      match C[j - n]? with
      | none => 0
      | some (_, args) =>
        if h : ∀ a ∈ args, a < j then
          1 + (args.attach.map fun a => depthAt n C a.1).foldr max 0
        else 0
  termination_by j => j
  decreasing_by exact h _ a.2

/-- The circuit's output on `x`: the value of its last gate. -/
def output (n : ℕ) (C : Circuit) (x : List Bool) : Bool := val n C x (n + C.length - 1)

/-- `L` has polynomial-size constant-depth circuits over AND, OR, NOT, MAJORITY. -/
def InTC0 (L : Lang) : Prop :=
  ∃ d c : ℕ, ∀ n : ℕ, ∃ C : Circuit,
    C.length ≤ n ^ c + c ∧ depthAt n C (n + C.length - 1) ≤ d ∧
      ∀ x : List Bool, x.length = n → (output n C x = true ↔ L x)

/-- Some language of NEXP has no polynomial-size constant-depth threshold circuits. -/
theorem main : ∃ L : Lang, InNEXP L ∧ ¬ InTC0 L := by
  sorry

end OMA.S_nexp_not_in_tc0
