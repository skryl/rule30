import Rule30.GridRevisitClockRailParityCrossStock

/-!
An unbounded command stream, with a raw moving zero cell before
each attempted command. Every read is on the same unmodified orbit.
The increasing observation times are explicit and exponential.
There is no stationary detector in this construction.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option Elab.async false
open Opposed (Joint)

namespace Register

def value (f : Program) (j : Nat) : Nat → Nat
  | 0 => j
  | k+1 => (f k).act (value f j k)

def Valid (f : Program) (j k : Nat) :=
  ∀r,r<k → (f r).safe (value f j r)

def index (n k : Nat) := n+4275*k
def clock (d k : Nat) := RingScan.date (d+4275*k) (517*k+89)
def site (d n k : Nat) := (↑(clock d k):Int) - ↑(index n k+771)

variable {x : Tape} {n i j k d : Nat} {f : Program}

theorem loop (hn : 2≤n) (h : Joint x n (i+1) j false) (u : drop x n=load f 0)
    (v : Valid f j k) :
    Joint (passes x (517*k)) (index n k) (i+229*k+1) (value f j k) false ∧
    drop (passes x (517*k)) (index n k)=load f k := by
  induction k with
  | zero => exact ⟨h,u⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := ih fun r hr => v r (by omega)
    rw [first] at b
    have z := command (by unfold index;omega) a b (v k (by omega))
    rw [←passes_add,show 517*k+517=517*(k+1) by omega,
      show index n k+4275=index n (k+1) by unfold index;omega,
      show i+229*k+229+1=i+229*(k+1)+1 by omega] at z
    exact z

theorem phase (hn : 2≤n) (h : Joint x n (i+1) j false) (u : drop x n=load f 0)
    (v : Valid f j k) :
    passes x (517*k+89) (index n k+771)=(value f j k != 0) ∧
    passes x (517*k+89) (index n k+772)=((f k).inc ^^ (value f j k != 0)) ∧
    passes x (517*k+315) (index n k+2813)=(value f j k+(f k).inc.toNat != 0) ∧
    passes x (517*k+315) (index n k+2814)=
      ((f k).dec ^^ (value f j k+(f k).inc.toNat != 0)) := by
  obtain ⟨a,b⟩ := loop hn h u v
  rw [first] at b
  rw [passes_add,passes_add]
  have l : 2≤index n k := by unfold index;omega
  exact ⟨(read l a b).1,(read l a b).2,afterAdd l a b⟩

theorem increasing (l : 89≤d) (k : Nat) : clock d k<clock d (k+1) := by
  have a := Nat.lt_two_pow_self (n:=d+4275*k)
  have b := Nat.lt_two_pow_self (n:=d+4275*(k+1))
  have g : 2^(d+4275*k)*2≤2^(d+4275*(k+1)) := by
    rw [←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold clock RingScan.date;omega

theorem probe (hn : 2≤n) (h : Joint x n (i+1) j false) (u : drop x n=load f 0)
    (v : Valid f j k) (l : n+772<d) :
    Rule30.run (RingScan.row x) (clock d k) (site d n k)=(value f j k != 0) ∧
    Rule30.run (RingScan.row x) (clock d k) (site d n k-1)=
      ((f k).inc ^^ (value f j k != 0)) := by
  have z := phase hn h u v
  have a : atTime x (clock d k) (index n k+771)=(value f j k != 0) :=
    (observe _ _ _ _ (by omega) (by unfold index;omega)).trans z.1
  have b : atTime x (clock d k) (index n k+772)=((f k).inc ^^ (value f j k != 0)) :=
    (observe _ _ _ _ (by omega) (by unfold index;omega)).trans z.2.1
  have s : site d n k-1=↑(clock d k)-(↑(index n k+772:Nat):Int) := by unfold site;omega
  rw [s]
  simpa only [site,atTime,Cascade.frame,Int.zero_add] using And.intro a b

theorem front (hn : 2≤n) (h : Joint x n (i+1) j false) (u : drop x n=load f 0)
    (v : Valid f j k) (l : n<d) (r : Nat) (hr : r≤i+229*k+1) :
    atTime x (RingScan.date (d+4275*k) (517*k)+15*r) (index n k-1)=(r != i+229*k+1) := by
  have a := (loop hn h u v).1.ahead
  rw [show index n k=index n k-1+1 by unfold index;omega] at a
  have z := forward_sample a hr
  rw [run_eq] at z
  have t : ∀p<d+4275*k,steps x (RingScan.date (d+4275*k) (517*k)) p=passes x (517*k) p := by
    intro p hp
    rw [←run_eq,observe _ _ _ _ (by omega) hp]
  rw [run_eq,steps_add,through t _ _ (by unfold index;omega)]
  exact z

end Register

end Rule30.Grid.Revisit.ClockRail.Parity.Cross
