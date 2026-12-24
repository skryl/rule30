import Rule30.CouplerStripeRiseSeekSchedule

/-! An adjacent return can be tested from the current pair
or the preceding pair. The second probe needs just one saved
pair verdict in addition to its live flag. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay.Seek
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
open Pair.Script (skip jump Small Turn Seen)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def one (x : Row) (t k : Nat) (a : Bool) :=
  Pair.read x t (k-a.toNat) (!a)

def More (x : Row) (m : Nat) := Turn x m (start m) false

def Signal (x : Row) (m : Nat) :=
  ∃k a,Pair.Mark x (start m) k a ∧ tick (start m)+3*k<tick (finish m) ∧
    one x (tick (finish m)) k a=.eq

def Reached (x : Row) (m : Nat) := ∀n,n<m → More x n

def Fire (x : Row) (m : Nat) := Reached x m ∧ Signal x m

def Report (x : Row) (m : Nat) := Fire (row x (phase x)) m

variable {m k : Nat} {i j : Int} {x : Row} {a : Bool}

theorem near (l : 8≤k) (a : Bool) :
    spot (k-a.toNat) (!a)=spot k a+1 := by
  cases a <;> simp [spot] <;> omega

theorem travel (p : Pivot.Enabled x) (a : Visit x (tick (start m)) i)
    (b : Visit x (tick (finish m)) j) :
    More x m ↔ tick (start m)+3*flight i<tick (finish m) ∧ j<i := by
  have l := pos m
  constructor
  · rintro ⟨k,u,v,w,r⟩
    obtain ⟨y,d⟩ := v.valid p l.1
    rw [a.unique d,time]
    exact ⟨w,(Pair.correct p (by omega) (by omega) b u).1.mp r⟩
  rintro ⟨w,r⟩
  obtain ⟨k,u,v⟩ := Pair.marked p l.1
  obtain ⟨y,d⟩ := v.valid p l.1
  rw [a.unique d,time] at w
  exact ⟨k,u,v,w,(Pair.correct p (by omega) (by omega) b u).1.mpr
    (by rwa [←a.unique d])⟩

theorem signal (p : Pivot.Enabled x) (a : Visit x (tick (start m)) i)
    (b : Visit x (tick (finish m)) j) :
    Signal x m ↔ tick (start m)+3*flight i<tick (finish m) ∧ j=i+1 := by
  have l := pos m
  constructor
  · rintro ⟨k,u,v,w,r⟩
    obtain ⟨y,d⟩ := v.valid p l.1
    rw [a.unique d,time,←near y]
    exact ⟨w,(Pair.correct p (k:=k-u.toNat) (by omega)
      (by cases u <;> simp <;> omega) b (!u)).2.1.mp r⟩
  rintro ⟨w,r⟩
  obtain ⟨k,u,v⟩ := Pair.marked p l.1
  obtain ⟨y,d⟩ := v.valid p l.1
  rw [a.unique d,time] at w
  rw [a.unique d,←near y] at r
  exact ⟨k,u,v,w,(Pair.correct p (k:=k-u.toNat) (by omega)
    (by cases u <;> simp <;> omega) b (!u)).2.1.mpr r⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay.Seek
