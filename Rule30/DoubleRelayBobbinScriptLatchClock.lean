import Rule30.DoubleRelayBobbinScriptLatchStep

/-! A pair of consecutive long controller blocks can only finish in the persistent stopping state. Conversely that state produces a long block at every later step. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Latch
open Track (Kind Controller Ready kind count sweep entry)
open Weave.Counter (Safe Move)
open Deck (Cell Item)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {Q : Type} {p : Program Q} {w : List (Cell Q)}

def long (p : Program Q) (w : List (Cell Q)) :=
  decide (entry (controller p) w=.before)

theorem long_iff :
    long p w=true ↔
      kind (controller p) w=.broadcast ∧ w.any (controller p).flag=true := by
  unfold long entry
  cases kind (controller p) w <;> cases w.any (controller p).flag <;> decide

theorem latched (g : Good p w) (h : Done p w) :
    long p w=true ∧ Track.step (controller p) w=w :=
  ⟨long_iff.mpr ⟨(held g h).1,(held g h).2.1⟩,(held g h).2.2.2⟩

theorem separate (h : kind (Deck.controller p) w=.broadcast) :
    kind (Deck.controller p) (Track.step (Deck.controller p) w) ≠ .broadcast := by
  cases w with
  | nil => contradiction
  | cons x w =>
    rw [Track.step,h]
    cases x with
    | plain q a =>
      change Deck.mode (p q)=.broadcast at h
      cases e : p q <;> rw [e] at h <;> contradiction
    | seam q =>
      change Deck.mode (p q)=.broadcast at h
      cases e : p q <;> rw [e] at h <;> contradiction
    | held q a | report q a =>
      change Deck.mode (p (Deck.dest q _ (p q)))≠.broadcast
      cases p (Deck.dest q _ (p q)) <;> simp [Deck.mode]

theorem adjacent (g : Good p w) (e : long p w=true)
    (u : long p (Track.step (controller p) w)=true) :
    Done p (Track.step (controller p) w) := by
  by_cases h : Done p w
  · rw [(latched g h).2];exact h
  apply Classical.byContradiction
  intro f
  have a := ((unchanged g h).1.symm.trans (long_iff.mp e).1)
  have b := ((unchanged (next g) f).1.symm.trans (long_iff.mp u).1)
  rw [(unchanged g h).2.2] at b
  exact separate a b

theorem reached (g : Good p w) :
    Halts (Track.step (controller p)) (Done p) w ↔
      Halts (Track.step (Deck.controller p)) (·=[]) w := by
  constructor
  · rintro ⟨n,t⟩
    induction n generalizing w with
    | zero => exact ⟨1,by rw [iterateSource,Track.step,show kind (Deck.controller p) w=.halt from t];rfl⟩
    | succ n ih =>
      by_cases h : Done p w
      · exact ⟨1,by rw [iterateSource,Track.step,show kind (Deck.controller p) w=.halt from h];rfl⟩
      obtain ⟨k,l⟩ := ih (next g) t
      rw [(unchanged g h).2.2] at l
      exact ⟨k+1,l⟩
  rintro ⟨n,t⟩
  induction n generalizing w with
  | zero => exact False.elim (g.active t)
  | succ n ih =>
    by_cases h : Done p w
    · exact ⟨0,h⟩
    obtain ⟨k,l⟩ := ih (g.next h) t
    exact ⟨k+1,by rw [iterateSource,(unchanged g h).2.2];exact l⟩

end Rule30.DoubleRelay.Bobbin.Script.Latch
