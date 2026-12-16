import Rule30.DoubleRelayBobbinShiftBank
import Rule30.CompassSirenRetryTime
import Rule30.CompassQueueLampMark

/-! One ordinary Rule 30 orbit for both conditional writes per
generation. Command openings and moving coordinates are external.
The intervention in ShiftReuse is a source edit only. -/
namespace Rule30.DoubleRelay.Bobbin.Shift.Feedback
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line)
open Ruler (frame)
set_option Elab.async false

def input (x y : Nat) := tape (source x y)
def seed (x y : Nat) := (Queue.code table).row (input x y)
def panel := Queue.panel table
def Visit (x y t u : Nat) := Siren.Visit table (seed x y) t u
def moment (t u : Nat) := u+panel.P*Queue.skip (3*t) false
def sample (x y t u : Nat) :=
  run (seed x y) (moment t u) (panel.tap (3*t+1)+↑(moment t u))

variable {x y t u : Nat}

theorem row (v : Visit x y t u) :
    frame (seed x y) u=panel.deck (3*t) (line table (input x y) t) := by
  have h : (CTS.initial table (input x y)).phase=Queue.phase table 0 := by
    apply Fin.ext
    simp [CTS.initial,Queue.phase]
  rw [Visit,seed,Queue.encoded] at v
  have g := (Siren.Retry.elapsed h v).1
  rw [Nat.zero_add] at g
  rw [seed,Queue.encoded]
  exact g

theorem sampled (v : Visit x y t u) :
    sample x y t u=true ↔ (line table (input x y) t).head?=some true := by
  change frame (seed x y) (u+panel.P*Queue.skip (3*t) false) (panel.tap (3*t+1))=true ↔ _
  rw [Ruler.add,row v,Queue.Panel.deck,←Queue.Panel.after,
    Queue.Panel.clock,Queue.Lamp.head]

def Reads (x y t : Nat) (b : Bool) (out : Word) :=
  (∃u≥t,Visit x y t u) ∧ ∀u,Visit x y t u →
    sample x y t u=b ∧ ∃v,line table (input x y) t=b::v ∧
      line table (input x y) (t+1)=v++(if sample x y t u then out else [])

theorem reads {b : Bool} {out : Word} (g : Write (init (source x y)) t b out) :
    Reads x y t b out := by
  obtain ⟨w,h,a⟩ := g
  change line table (input x y) t=b::w at h
  obtain ⟨v,u⟩ := Siren.complete (m:=t) (Queue.ready table (input x y)) (by change line table (input x y) t≠[];rw [h];simp)
  refine ⟨⟨v,(Siren.sound (Queue.ready _ _) u).1,u⟩,fun z q => ?_⟩
  have e : sample x y t z=b := by rw [Bool.eq_iff_iff,sampled q,h];simp
  rw [e]
  exact ⟨rfl,w,h,a⟩

def Pair (x y k : Nat) (b : Bool) :=
  let s := source x y
  Reads x y (readAt s (k+1)) b X ∧
  Reads x y (bankAt s k) b (ForwardLoom.Bobbin.copies Y 2)

theorem both (x y k : Nat) : Pair x y k (bit (source x y) k) :=
  ⟨reads (returned _ _),reads (bank _ _)⟩

theorem arbitrary (y : Nat) (f : Nat → Bool) (m : Nat) :
    ∃x,0<x ∧ x≤2^m ∧ ∀j<m,Pair x y j (f j) := by
  obtain ⟨n,h,l,e⟩ := choose y f m
  exact ⟨n,h,l,fun j a => by rw [←e _ a];exact both _ _ _⟩

theorem aperiodic (x y : Nat) (h : 0<x) (v p : Nat) (pos : 0<p) :
    ∃k≥v,∃b,Pair x y k b ∧ Pair x y (k+p) (!b) := by
  obtain ⟨k,l,e⟩ := changing (source x y) h v p pos
  exact ⟨k,l,_,both x y k,by rw [←Bool.eq_not_of_ne e];exact both _ _ _⟩

end Rule30.DoubleRelay.Bobbin.Shift.Feedback
