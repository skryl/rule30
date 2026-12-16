import Rule30.WatchHeadCanalRefrainResult

import Rule30.CompassQueueFlareRetryScan
import Rule30.CompassQueueFlareRetryCalibrate

/-! Two independent inputs, two generated data rays and one fixed
detector. Setting either diagnostic switch suppresses its generated
high if present. With both switches off this is ordinary Rule 30. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad
open Flare.Retry
open Quick.Seven.Library.Steer (Present base)
open Fast (Top)

def fuel (a b : Bool) :=
  0xdd0d077ba098970 ^^^ (a.toNat<<<53) ^^^ (b.toNat<<<50)
def board (a b : Bool) := Anchor.put (fuel a b)

theorem upper (a b : Bool) : Top (board a b) 42 (fuel a b) :=
  Anchor.supply _

theorem toggle (a b : Bool) :
    Flare.Copy.flip (board a b) 95=board (!a) b ∧
    Flare.Copy.flip (board a b) 92=board a (!b) := by
  unfold board
  rw [show (95:Int)=42+↑(53:Nat) by decide,show (92:Int)=42+↑(50:Nat) by decide,
    Anchor.switch,Anchor.switch,
    show fuel a b ^^^ 2^53=fuel (!a) b by cases a <;> cases b <;> decide +kernel,
    show fuel a b ^^^ 2^50=fuel a (!b) by cases a <;> cases b <;> decide +kernel]
  exact ⟨rfl,rfl⟩

def block (a b p q : Bool) (t : Nat) : Option Nat :=
  if !a && p && t==266 then some (352+b.toNat)
  else if !b && q && t==(1330+68*a.toNat) then some (1412+69*a.toNat) else none

def update (x : Row) : Option Nat → Row
  | none => x
  | some j => Flare.Copy.flip x ↑j

def history (a b p q : Bool) : Nat → Row
  | 0 => board a b
  | t+1 => update (Rule30.step (history a b p q t)) (block a b p q (t+1))

variable (a b p q : Bool)

theorem ordinary : history a b false false=run (board a b) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [history,ih,run,show block a b false false (t+1)=none by simp [block]]
    rfl

private theorem protectedStep (t : Nat) (i : Int) (l : i<↑(t/11:Nat)+44) :
    history a b p q (t+1) i=Rule30.step (history a b p q t) i := by
  rw [history,block]
  split
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    rw [update,Flare.Copy.flip,if_neg (by omega)]
  split
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    rw [update,Flare.Copy.flip,if_neg (by cases a <;> simp at h ⊢ <;> omega)]
  rfl

private theorem segment (k r : Nat) (l : r≤11) (i : Int) (g : i+↑r<↑k+44) :
    history a b p q (11*k+r) i=run (history a b p q (11*k)) r i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [←Nat.add_assoc,protectedStep _ _ _ _ _ _ (by omega),run,Rule30.step,Rule30.step]
    rw [ih (by omega) _ (by omega),ih (by omega) i (by omega),ih (by omega) _ (by omega)]

theorem front (k : Nat) : Present (history a b p q (11*k)) ↑k true := by
  induction k with
  | zero => exact Anchor.prepared _
  | succ k ih =>
    have h : Present (run (history a b p q (11*k)) 11) (↑k+1) true := ih.next
    rw [Nat.mul_succ,Int.natCast_succ]
    constructor
    · intro i hi
      rw [segment _ _ _ _ _ _ (by decide) _ (by omega)]
      exact h.below i hi
    intro i hi
    change i<32 at hi
    rw [segment _ _ _ _ _ _ (by decide) _ (by omega)]
    exact h.window i hi

theorem wind (t : Nat) : Anchor.Wind (history a b p q t) t := by
  obtain ⟨k,r,l,rfl⟩ : ∃k r,r<11 ∧ t=11*k+r := ⟨t/11,t%11,by omega,by omega⟩
  have h := Anchor.field (front a b p q k) l
  constructor
  · rw [segment _ _ _ _ _ _ (by omega) _ (by omega)]
    exact h.1
  intro i hi
  rw [segment _ _ _ _ _ _ (by omega) _ (by omega)]
  exact h.2 i hi

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad
