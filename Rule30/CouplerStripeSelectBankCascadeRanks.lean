import Rule30.CouplerStripeSelectBankCascadeEvent

/-! Rank addresses and the point after which the first local
event is exactly the first 01. The upper bound in the search only
proves termination. It does not exclude any early event. -/
namespace Rule30.WriteChain.Select.Bank.Cascade
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Source)
open Strip.Head.Train.Compare.Order.Bridge.Bank

def Loaded (x : Row) (s : Nat) := ∃w q,installed x s 2 w q

def index (x : Row) (s n : Nat) := dest x s n

def wake (x : Row) (s n : Nat) := fromTime x s n+interval n+1

def settledAt (x : Row) (s n : Nat) := wake x s n+interval n

def first (x : Row) (s n t : Nat) :=
  seek x (index x s n) t (wake x s n+interval n+1)

variable {x : Row} {s n t v : Nat}

theorem engine (h : Loaded x s) (n : Nat) :
    Source x (wake x s n) (index x s n) (interval n) := by
  obtain ⟨_,_,a⟩ := h
  exact (Quartet.newEngine a n).source

theorem separated (h : Loaded x s) (n : Nat) :
    index x s n+10≤index x s (n+1) := by
  obtain ⟨_,_,a⟩ := h
  exact Quartet.spaced a n

theorem coordinates (h : Loaded x s) :
    index x s 0=30 ∧ index x s 1=118 ∧ index x s 2=214124 := by
  obtain ⟨_,_,a⟩ := h
  exact Rule30.WriteChain.Bank.ClockLoad.coordinates (alignedRow a)

theorem double (n : Nat) : interval (n+1)=interval n+interval n :=
  Strip.Head.Train.Compare.Order.Bridge.Bank.double n

theorem increasing (h : Loaded x s) {m : Nat} (l : n≤m) :
    settledAt x s n≤settledAt x s m := by
  obtain ⟨_,_,a⟩ := h
  have g := Strip.Head.Train.Compare.Order.Bridge.Bank.settled (alignedRow a) l
  have c : interval n≤interval m :=
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0<2) l)
  unfold settledAt wake fromTime
  omega

theorem earliest (h : Loaded x s) (n t : Nat) :
    First x (index x s n) t (first x s n t) := by
  have g := engine h n
  have e : interval n%2=0 := by unfold interval Strip.Head.Train.Compare.Order.Bridge.Bank.span;omega
  obtain ⟨v,a,b,c⟩ := found g (t:=wake x s n+t) (by omega) e
  exact search ⟨v,by omega,by omega,(actual g (by omega)).mpr c⟩

theorem track (h : Loaded x s) (n : Nat) :
    Rail.tracking x (wake x s n) (index x s n) (interval n) true := by
  obtain ⟨_,_,a⟩ := h
  intro u l
  have r := Strip.Head.Train.Compare.Order.Bridge.Bank.active a n u (by unfold wake at l;omega)
  exact ⟨r.lower,r.flip.trans (Bool.xor_true _).symm⟩

theorem periodic (h : Loaded x s) (l : settledAt x s n<t) :
    Stamp x (index x s n) (t+interval n) ↔ Stamp x (index x s n) t := by
  have g := engine h n
  unfold settledAt at l
  have c := Relay.align g (w:=t-1) (by omega) (track h n)
  rw [actual g (by omega),actual g (by omega),show t+interval n=t-1+interval n+1 by omega]
  have y := Relay.marker (x:=x) (j:=index x s n) (u:=t-1)
  rw [show t-1+1=t by omega] at y
  rw [←Relay.marker,c,y]

theorem repeats (h : Loaded x s) (l : settledAt x s n≤t) :
    first x s n (t+interval n)=first x s n t+interval n :=
  unique (earliest h _ _) (shifted (fun _ b => periodic h (by omega)) (earliest h _ _))

end Rule30.WriteChain.Select.Bank.Cascade
