import Rule30.TrackSignalAnchor

namespace Rule30.TrackSignal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine Stops)
open Track (machine thin)
set_option maxRecDepth 8192
set_option Elab.async false

/-! A uniform gap bound for every raw Track command, including
the middle of a write. A complete record starts with at most three
zeros and ends in at most nine. -/

def Safe : Nat → Word → Prop
  | d,[] => d≤9
  | d,false::w => Safe (d+1) w
  | d,true::w => d≤12 ∧ Safe 0 w

def Complete (w : Word) := ∀ d, d≤9 → Safe d w
def Legal (w : Word) := ∃ d, Safe d w

theorem Safe.append {u v : Word} {d : Nat} (a : Safe d u) (b : Complete v) :
    Safe d (u++v) := by
  induction u generalizing d with
  | nil => exact b _ a
  | cons x u ih =>
    cases x
    · exact ih a
    exact ⟨a.1,ih a.2⟩

theorem Complete.append {u v : Word} (a : Complete u) (b : Complete v) :
    Complete (u++v) := fun i l => Safe.append (a i l) b

theorem blank : Complete [] := fun _ h => h

theorem input (w : Word) : Complete (Weave.input w) := by
  induction w with
  | nil => exact blank
  | cons a w ih =>
    rw [Weave.input,List.flatMap_cons]
    refine Complete.append ?_ ih
    intro d h
    cases a <;> simp [Weave.letter,Safe] <;> omega

def tagged (v : Word) := Weave.middle (v.map some++[none])
def piece (x : Bool) := Weave.record (some x)

theorem pieceSafe (a : Bool) : Complete (piece a) := by
  intro d h
  cases a <;> simp [piece,Weave.record,Safe] <;> omega

theorem taggedSafe (v : Word) (h : v≠[]) : Complete (tagged v) := by
  induction v with
  | nil => exact (h rfl).elim
  | cons x v ih =>
    cases v with
    | nil =>
      intro d g
      cases x <;> simp [tagged,Weave.middle,Weave.record,Safe] <;> omega
    | cons y v => exact (pieceSafe x).append (ih (by simp))

end Rule30.TrackSignal
