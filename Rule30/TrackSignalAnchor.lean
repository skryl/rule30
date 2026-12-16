import Rule30.DoubleRelayBobbinTrackZero

namespace Rule30.TrackSignal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine Stops)
open Track (machine thin)
set_option maxRecDepth 8192
set_option Elab.async false

/-! A literal track selector with a recurrent high branch. -/
def Anchor (P : Word) (s : Nat) :=
  P.length=2^s*5 ∧ P[2^s*2]?=some true

theorem choose (P w : Word) (s : Nat) (a : Bool)
    (l : w.length=2^s*5) (h : w[2^s*2]?=some a) :
    (machine P).state (false,w) (s+2)=(false,Track.emit P a) := by
  obtain ⟨v,d,e,f⟩ := Track.residue P w s 1 l
  have g : v=[a] := by
    cases v with
    | nil => simp at e
    | cons b v =>
      have p := f 0
      change some b=w[2^s*2]? at p
      rw [h] at p
      have r : v=[] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at e;omega)
      rw [r,Option.some.inj p]
  rw [d,g,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem anchor {P : Word} {s : Nat} (a : Anchor P s) :
    (machine P).state (false,P) (s+2)=(false,P) :=
  choose P P s true a.1 a.2

theorem repeats {P : Word} {s : Nat} (a : Anchor P s) (j : Nat) :
    (machine P).state (false,P) (j*(s+2))=(false,P) := by
  induction j with
  | zero => rw [Nat.zero_mul];rfl
  | succ j ih => rw [Nat.succ_mul,Machine.advance,ih,anchor a]

theorem immortal {P : Word} {s : Nat} (a : Anchor P s) :
    ¬Stops (machine P).compile (false,P) := by
  rw [Machine.terminal]
  rintro ⟨j,h⟩
  have u : P≠[] := by
    have := Nat.two_pow_pos s
    have v := a.1
    intro g;rw [g,List.length_nil] at v;omega
  refine Track.prior (machine P) (false,P) (j*(s+2)) ?_ j
    (Nat.le_mul_of_pos_right _ (by omega)) h
  rw [repeats a];exact u

theorem selected {P : Word} {s : Nat} (a : Anchor P s) (w : Word) (n : Nat) (b : Bool)
    (l : w.length=2^n*5) (h : w[2^n*2]?=some b) :
    Stops (machine P).compile (false,w) ↔ b=false := by
  rw [Track.shifted (machine P) (false,w) (n+2),choose P w n b l h]
  cases b
  · exact iff_of_true (Track.zero P 1) rfl
  exact iff_of_false (immortal a) (by decide)

end Rule30.TrackSignal
