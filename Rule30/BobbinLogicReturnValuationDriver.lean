import Rule30.BobbinLogicReturnValuationProgram

/-! A sufficient interface for a uniform two-mode program. These are
conditional results. The finite-depth installer gives no fixed pair
of words satisfying these recurrence equations. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Valuation
open HiddenTile.Ivy.Fifo (line)
open Tail Tail.Trio
open Action (rep)
set_option Elab.async false

def target (c : Phase → Tape) (s : Phase) (i : Site) :=
  if (op s i).isSome then c (next s i) else Branch.answer (result s i)

/-- Five transitions suffice. The low-1 arm in scale mode cannot
contribute to a terminating program because its abstract action is
the identity. No uniform clock or specific route is required here. -/
def Recurs (c : Phase → Tape) :=
  ∀s i, (s≠.scale ∨ i≠1) → ∀n, ∃k,
    turns (Trio.board (c s) (5*n+digit i)) k =
    Trio.board (target c s i) (Branch.eval (op s i) n)

/-- These five finite word checks suffice on the known clock paths.
The two self-returns, one mode change and two stops share two words. -/
def Fits (c : Phase → Tape) :=
  ∀s i, (s≠.scale ∨ i≠1) →
    Drift.Sends (Branch.signal (op s) i) (c s) (Branch.exit (op s) i)
      (rep unit (Branch.add (op s i)) ++ target c s i)

theorem recurs {c : Phase → Tape} (h : Fits c) : Recurs c :=
  fun s i a n => ⟨Branch.duration (op s),Branch.runSite (h s i a) n⟩

theorem arrive {c : Phase → Tape} (r : Recurs c)
    {d n : Nat} {s : Phase} {b : Bool} (h : Run d s n b) :
    ∃t, turns (Trio.board (c s) n) t=Trio.board (Branch.answer b) 0 := by
  induction h with
  | @stop d s i n h =>
    have a : s≠.scale ∨ i≠1 := by
      by_cases x : s=.scale
      · subst s
        exact .inr fun y => by subst i; contradiction
      exact .inl x
    obtain ⟨k,g⟩ := r s i a n
    rw [target,h] at g
    exact ⟨k,g⟩
  | @step d s i n b o h _ ih =>
    by_cases a : s≠.scale ∨ i≠1
    · obtain ⟨k,g⟩ := r s i a n
      obtain ⟨t,z⟩ := ih
      refine ⟨k+t,?_⟩
      rw [turns.add,g,target,h]
      exact z
    have x : s=.scale := by
      by_cases u : s=.scale
      · exact u
      exact False.elim (a (.inl u))
    have y : i=1 := by
      by_cases u : i=1
      · exact u
      exact False.elim (a (.inr u))
    subst s i
    have e : o=stall := (Option.some.inj h).symm
    subst o
    exact ih

/-- With any one solution to the five returns, the *same* finite
controller handles the whole promise, with no depth in the encoding. -/
theorem uniform {c : Phase → Tape} (r : Recurs c) (t z : Nat) (b : Bool) :
    (∃u,line Bobbin.source (Trio.tape (c .scale) (count (size t z b))) u=[]) ↔ b=true :=
  Branch.iff_answer (arrive r (executes t z b (Nat.le_refl _)))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Valuation
