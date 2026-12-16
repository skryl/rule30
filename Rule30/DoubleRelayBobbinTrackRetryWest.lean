import Rule30.DoubleRelayBobbinTrackRetrySignal
import Rule30.CouplerSurgeReceiver

/-! All three head classes at an unmodified Queue opening. The empty
head can release as long a westward blank corridor as required.
A low head produces a collision at the second tap and a high head
produces a collision at the first, independently of the tail. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.West
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Coupler.Surge (Hit ClearFor)
open Queue (Panel)
set_option Elab.async false

def echo (j r k : Nat) := 2^j*(8*(2^r*(k+1))-1)

def send (q : Panel) (j r k : Nat) (x : Row) := q.after x (echo j r k)

variable (q : Panel) (j r k : Nat)

private theorem pos : 0<2^r*(k+1) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)

theorem late : k<echo j r k := by
  have := Nat.le_mul_of_pos_left (k+1) (Nat.two_pow_pos r)
  exact Nat.lt_of_lt_of_le (by omega : k<8*(2^r*(k+1))-1)
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

theorem empty :
    send q j r k (q.deck j [])=q.stream (2^(j+3+r)*(k+1)) := by
  have z := pos r k
  rw [send,Queue.Panel.deck,q.clock,Queue.vacant,echo,Nat.pow_add _ (j+3),Nat.pow_add _ j,
    show (2:Nat)^3=8 by rfl,Nat.mul_assoc,Nat.mul_assoc]
  congr 1
  rw [Nat.add_comm,←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]

theorem clear :
    q.clear (j+3+r) (send q j r k (q.deck j []))=true := by
  rw [empty,q.reset]
  exact Nat.dvd_mul_right ..

theorem low (u : Word) :
    q.touch (send q j r k (q.deck j (false::u))) (j+2) := by
  let a := 2^r*(k+1)
  have z : 0<a := pos r k
  rw [send,Queue.Panel.deck,q.clock,Queue.formula,Queue.body,echo,←Nat.mul_add]
  have e : 4+2*false.toNat+8*Queue.body u+1+(8*a-1)=
      4*(2*(Queue.body u+a)+1) := by simp;omega
  rw [e,←Nat.mul_assoc,show 2^j*4=2^(j+2) from (Nat.pow_add 2 j 2).symm]
  exact q.tagged ..

theorem high (u : Word) :
    q.touch (send q j r k (q.deck j (true::u))) (j+1) := by
  let a := 2^r*(k+1)
  have z : 0<a := pos r k
  rw [send,Queue.Panel.deck,q.clock,Queue.formula,Queue.body,echo,←Nat.mul_add]
  have e : 4+2*true.toNat+8*Queue.body u+1+(8*a-1)=
      2*(2*(2*(Queue.body u+a)+1)+1) := by simp;omega
  rw [e,←Nat.mul_assoc,←Nat.pow_succ]
  exact q.tagged ..

theorem distance : j+1≤q.distance j := by
  have l := Coupler.Surge.length q 0 j
  rw [Nat.zero_add] at l
  have a := (q.geometry 0).1
  omega

private theorem clear_for {x : Row} {b : Nat} (h : q.clear b x=true) (l : 2≤q.distance b) :
    ClearFor x (Copper.site q b) (q.distance b/2) := by
  obtain ⟨p,d⟩ := CopperGuard.clocked q b h l
  exact ⟨fun i g => d i (by unfold CopperGuard.opening;omega),p⟩

private theorem passes {x : Row} {b a l : Nat} (h : q.clear l x=true)
    (e : b+2≤l) (z : a<q.distance b/2) :
    CopperGuard.Knock (run x a) (Copper.site q b) := by
  have c : q.clear b x=true := by
    obtain ⟨t,f⟩ := (q.blank _ _).mp h
    exact (q.blank _ _).mpr ⟨t,fun i r g => f _ (Int.lt_trans (q.decreasing (by omega)) r) g⟩
  exact (Coupler.Surge.verdict z (clear_for q c (by omega))).mpr (Coupler.Surge.passes q h e)

theorem collision {x : Row} {b a : Nat} (h : q.touch x b) (z : a<q.distance b/2) :
    ¬CopperGuard.Knock (run x a) (Copper.site q b) :=
  mt (Coupler.Surge.verdict z (clear_for q h.1 (by omega))).mp (Coupler.Surge.stopped q h.1 h.2)

def both (q : Panel) (j : Nat) (x : Row) :=
  CopperGuard.Knock x (Copper.site q (j+1)) ∧ CopperGuard.Knock x (Copper.site q (j+2))

theorem receives (w : Word) (a : Nat) (l : a<q.distance (j+1)/2) :
    both q j (run (send q j (r+1) k (q.deck j w)) a) ↔ w=[] := by
  have b : a<q.distance (j+2)/2 := by
    have : q.distance (j+1)+1≤q.distance (j+2) := Coupler.Surge.length q (j+1) 1
    omega
  cases w with
  | nil =>
    have h := clear q j (r+1) k
    exact iff_of_true ⟨passes q h (by omega) l,passes q h (by omega) b⟩ rfl
  | cons x w =>
    cases x
    · exact iff_of_false (fun h => collision q (low q j (r+1) k w) b h.2) (by simp)
    exact iff_of_false (fun h => collision q (high q j (r+1) k w) l h.1) (by simp)

end Rule30.DoubleRelay.Bobbin.Track.Retry.West
