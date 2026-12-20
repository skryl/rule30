import Rule30.TrackSpoolDuoStart
import Rule30.TrackSpoolQuadCutOrbit

/-! A one-cell intervention on a displayed high of the first
command. A changed high bit propagates through every remaining
symbol gate, since the low scan is unaffected by this cut. -/
namespace Rule30.TrackSpool.Duo.Strike
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
open Quad (Q code rotate tile)
open Quad.Cut (Changed Opposite extended prepended turned)
open Cross (cross)
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

def mark (q : Q) := 76*q.lo.toNat+33
def position (q : Q) (i : Nat) := 304*i+mark q

variable {α : Type} {q d : Q} {r i j k : Nat}

theorem sent (u : Action) (h : Opposite true q d) :
    Opposite true (advance u q) (advance u d) := by
  simp only [Opposite,↓reduceIte] at h
  simp [Opposite,advance,h.1,h.2]

theorem through (u : Sym α → Action) (v : List (Sym α)) (h : Opposite true q d) :
    Opposite true (scan u q v) (scan u d v) := by
  induction v generalizing q d with
  | nil => exact h
  | cons s v ih => exact ih (sent (u s) h)

theorem contact (l : q.lo=false) :
    Changed true q (Quad.pair true) 33 (rotate q) := by
  rcases q with ⟨b,h⟩
  change b=false at l
  subst b
  refine ⟨rotate ⟨false,!h⟩,?_,?_⟩
  · unfold Opposite;cases h <;> decide
  cases h <;> decide +kernel

theorem fired (q : Q) : Changed true q (tile true) (mark q) q := by
  have same (c : Q) : Quad.turn (rotate c) 3=c := by
    rcases c with ⟨l,h⟩
    cases l <;> cases h <;> rfl
  cases l : q.lo
  · rw [mark,l]
    apply extended (u:=Cross.fill (Quad.pair true) 3) (contact l)
      (by rw [Quad.pairWidth];decide) (Quad.pairNext q true)
    intro a f
    have h : Opposite true (Quad.turn (rotate q) 3) (Quad.turn a 3) := turned (turned (turned f))
    rw [same] at h
    exact ⟨_,h,Quad.four _ _ _⟩
  have d : Changed true (rotate q) (Cross.fill (Quad.pair true) 3) 33 q := by
    have lo : (rotate q).lo=false := by simp [rotate,l]
    apply extended (u:=Cross.fill (Quad.pair true) 2) (contact lo)
      (by rw [Quad.pairWidth];decide) (Quad.pairNext _ true)
    intro a f
    have h : Opposite true (Quad.turn (rotate q) 3) (Quad.turn a 2) := turned (turned f)
    rw [same] at h
    exact ⟨_,h,Quad.four _ _ _⟩
  rw [mark,l]
  exact prepended (Quad.pairNext q true) d

theorem short (q : Q) : mark q<304 := by rw [mark];cases q.lo <;> decide

theorem inside (q : Q) (h : i<r) : position q i<304*r := by
  have := short q
  unfold position
  omega

theorem sector (q : Q) (h : i<r) : Changed true q (segment r true) (position q i) q := by
  induction i generalizing r with
  | zero =>
    cases r with
    | zero => omega
    | succ r =>
      rw [position,Nat.mul_zero,Nat.zero_add]
      apply extended (u:=segment r true) (fired q)
        (by rw [Quad.tileWidth];exact short q) (Quad.neutral q true)
      exact fun d a => ⟨d,a,hold d r true⟩
  | succ i ih =>
    cases r with
    | zero => omega
    | succ r =>
      have d := prepended (Quad.neutral q true) (ih (r:=r) (by omega))
      rw [Quad.tileWidth] at d
      rw [show position q (i+1)=304+position q i by unfold position;omega]
      exact d

def panel (q : Q) (r j i : Nat) := 304*r*j + position q i

theorem panelInside (q : Q) (h : i<r) (l : j<k) : panel q r j i<304*r*k := by
  have := inside q h
  have d := Nat.mul_le_mul_left (304*r) (show j+1≤k from l)
  rw [Nat.mul_succ] at d
  unfold panel
  omega

theorem fieldHit (q : Q) {js : List Nat} (h : i<r) (l : js[j]?=some k) :
    Changed true q (field r k js) (panel q r j i) q := by
  induction js generalizing j with
  | nil => contradiction
  | cons b js ih =>
    rw [field,List.flatMap_cons,←field]
    cases j
    · have y : b=k := by simpa using l
      subst b
      rw [decide_eq_true rfl,panel,Nat.mul_zero,Nat.zero_add]
      apply extended (sector q h) (by rw [segmentWidth];exact inside q h) (hold q r true)
      exact fun d a => ⟨d,a,fieldHold d _ _ _⟩
    rename_i j
    have d := prepended (hold q r (decide (k=b))) (ih (j:=j) l)
    rw [segmentWidth] at d
    rw [show panel q r (j+1) i=304*r+panel q r j i by unfold panel;rw [Nat.mul_succ];omega]
    exact d

variable (a : Alphabet α) (u : Sym α → Action)

theorem unitHit (q : Q) (t : Sym α) (h : i<r) :
    Changed true q (unit a r u t) (panel q r (a.place t) i) (advance (u t) q) := by
  have l : (List.range (a.B/2))[a.place t]?=some (a.place t) := by simp [a.inside t]
  apply extended (fieldHit q h l)
    (by rw [fieldWidth,List.length_range];exact panelInside q h (a.inside t)) (fieldHold _ _ _ _)
  exact fun d y => ⟨_,sent _ y,encode _ _⟩

end Rule30.TrackSpool.Duo.Strike
