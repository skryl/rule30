import Rule30.Carrier
import Rule30.CouplerStripeQuartetPair

/-! A permanent high east of the source makes the next ray its
complement with one tick of delay. The following five raw cells form
the finite state. There is no condition on the remaining row. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def pack (a b c d e : Bool) : Cell :=
  ⟨(a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat)%32,Nat.mod_lt _ (by decide)⟩

def digit (u v : Bool) : Op := ⟨(u.toNat+2*v.toNat)%4,Nat.mod_lt _ (by decide)⟩

theorem last (a b c d e : Bool) : command (pack a b c d e)=digit d e := by
  decide +revert +kernel

theorem exactDigit (a b c d : Bool) : digit a b=digit c d → a=c ∧ b=d := by
  decide +revert +kernel

theorem combine (a b c d e q : Bool) :
    pack (localRule true (!q) a) (localRule (!q) a b)
      (localRule a b c) (localRule b c d) (localRule c d e)=move (pack a b c d e) q := by
  decide +revert +kernel

def cells (x : Row) (k : Int) (t : Nat) :=
  pack (ray x t (k+3)) (ray x t (k+4)) (ray x t (k+5)) (ray x t (k+6)) (ray x t (k+7))

structure Source (x : Row) (s : Nat) (k : Int) (P : Nat) : Prop where
  zero : ∀t,s≤t → ray x t (k-1)=false
  flips : ∀t,s≤t → ray x (t+P) k=(!ray x t k)
  high : ray x s (k+1)=true

variable {x : Row} {k : Int} {s t P : Nat}

theorem Source.stays (h : Source x s k P) (l : s≤t) : ray x t (k+1)=true := by
  obtain ⟨n,rfl⟩ : ∃n,t=s+n := ⟨t-s,by omega⟩
  clear l
  induction n with
  | zero => exact h.high
  | succ n ih =>
    rw [←Nat.add_assoc,Carrier.advance,show k+1-2=k-1 by omega,
      h.zero _ (by omega),ih]
    simp [localRule]

theorem Source.read (h : Source x s k P) (l : s≤t) :
    ray x (t+1) (k+2)=(!ray x t k) := by
  rw [Carrier.advance,show k+2-1=k+1 by omega,Int.add_sub_cancel,h.stays l]
  simp [localRule]

theorem Source.moves (h : Source x s k P) (l : s≤t) :
    cells x k (t+1+1)=move (cells x k (t+1)) (ray x t k) := by
  rw [cells,cells,←combine,←h.read l,←h.stays (t:=t+1) (by omega)]
  rw [Carrier.advance x (t+1) (k+3),Carrier.advance x (t+1) (k+4),
    Carrier.advance x (t+1) (k+5),Carrier.advance x (t+1) (k+6),
    Carrier.advance x (t+1) (k+7)]
  simp only [show k+3-2=k+1 by omega,show k+3-1=k+2 by omega,
    show k+4-2=k+2 by omega,show k+4-1=k+3 by omega,
    show k+5-2=k+3 by omega,show k+5-1=k+4 by omega,
    show k+6-2=k+4 by omega,show k+6-1=k+5 by omega,
    show k+7-2=k+5 by omega,show k+7-1=k+6 by omega]

end Rule30.WriteChain.Quartet
