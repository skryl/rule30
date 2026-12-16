import Rule30.QueueDialCollisionResult

/-! Locate a common run of 2^d flags for every positive population. The number of source blocks and d alone give the command interval. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Flag (mark carries)
open Collision (machine root idle q)
set_option maxRecDepth 4096

def peak (n d : Nat) := 2^(n+8+d+n)
def spot (n d i : Nat) := peak n d - 2^d+i

private theorem square (r : Nat) (l : 7≤r) : r*r≤2^(r-1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases a : 7≤r
    · specialize ih a
      have p : 2*r+1≤r*r := by
        have := Nat.mul_le_mul_right r a
        omega
      rw [Nat.mul_succ,Nat.succ_mul,show r+1-1=(r-1)+1 by omega,Nat.pow_succ];omega
    rw [show r=6 by omega];decide

theorem margin {r n d : Nat} (l : n+8+d≤r) :
    (r+2)*n+2^d<2^r := by
  have x := square r (by omega)
  have y := Nat.pow_le_pow_right (by decide : 0<2) (show d≤r-1 by omega)
  have a := Nat.mul_le_mul_left (r+2) (show n+2≤r by omega)
  rw [Nat.mul_add,Nat.add_mul r 2 r] at a
  have := congrArg (fun k => 2^k) (show r=(r-1)+1 by omega)
  dsimp only at this
  rw [Nat.pow_succ] at this
  omega

private theorem straddle (h u m t : Nat)
    (lo : 2^u*h<t) (hi : t≤2^(u+m)*h) :
    ∃r,u≤r ∧ r<u+m ∧ 2^r*h<t ∧ t≤2^r*(h+h) := by
  induction m with
  | zero => rw [Nat.add_zero] at hi;omega
  | succ m ih =>
    by_cases g : t≤2^(u+m)*h
    · obtain ⟨r,a,b,c,e⟩ := ih g
      exact ⟨r,a,by omega,c,e⟩
    rw [←Nat.add_assoc,Nat.pow_succ, Nat.mul_assoc, Nat.two_mul] at hi
    exact ⟨u+m,by omega,by omega,by omega,hi⟩

theorem large (n d : Nat) : 2^d<peak n d :=
  by
    have a := Nat.pow_le_pow_right (by decide : 0<2) (show d+1≤n+8+d+n by omega)
    rw [Nat.pow_succ] at a
    unfold peak
    have := Nat.two_pow_pos d
    omega

theorem common {h z n d i : Nat} (l : i<2^d)
    (qty : h+z=n) (p : 0<h) :
    ∃r,n+8+d≤r ∧
      (r+1)*z+2^r*h≤spot n d i ∧
      spot n d i<(r+2)*z+2^r*(h+h) ∧
      ∀k s : Nat,s≤z → (r+1)*z+2^r*k+s≠spot n d i := by
  have f : 2^(n+8+d)*h<peak n d := by
    unfold peak;rw [Nat.pow_add _ (n+8+d) n]
    exact Nat.mul_lt_mul_of_pos_left (show h<2^n by have := Nat.lt_two_pow_self (n:=n);omega) (Nat.two_pow_pos _)
  obtain ⟨r,u,v,w,a⟩ := straddle h (n+8+d) n (peak n d) f (Nat.le_mul_of_pos_right _ p)
  have o := margin u
  have q := Nat.mul_le_mul_left (r+2) (show z≤n by omega)
  rw [Nat.add_mul,Nat.add_mul] at q
  rw [Nat.add_mul] at o
  let t := 2^(n+8+d+n-r)
  have b : peak n d=2^r*t := by
    rw [peak,show 2^r*t=2^(r+(n+8+d+n-r)) from (Nat.pow_add ..).symm, Nat.add_sub_of_le (by omega)]
  have low (k : Nat) (m : 2^r*k<peak n d) :
      (r+1)*z+2^r*k+z<peak n d-2^d := by
    have g : k+1≤t := by
      apply Nat.lt_of_not_ge
      intro e
      have := Nat.mul_le_mul_left (2^r) e
      omega
    have j := Nat.mul_le_mul_left (2^r) g
    rw [Nat.mul_succ] at j
    rw [Nat.succ_mul]
    have := large n d
    omega
  refine ⟨r,u,by unfold spot;have := low h w;omega,by
    unfold spot;have := large n d;omega,?_⟩
  intro k s g
  unfold spot
  by_cases m : 2^r*k<peak n d
  · have := low k m;omega
  have := large n d
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
