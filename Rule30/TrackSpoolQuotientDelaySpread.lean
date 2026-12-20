import Rule30.TrackSpoolQuotientDelayPaceHalf
import Rule30.TrackSpoolQuotientDelayTaps

/-!
The 68-tick carrier west of the parity separator. A single one at
the east edge of the blank continuation gives an unbounded register.
Each sample flips on addition of its power of two. Very late samples
cannot yet see small delays in the unshifted register.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Spread
open LampStop.Octave.Half
open HiddenTile HiddenFollow.Phase Arithmetic
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500

def input (t : Nat) : Arithmetic.Signal :=
  let v := LampStop.Octave.Half.clock t
  (v.testBit 0,v.testBit 1)

def flow : Nat → Transform
  | 0 => id
  | t+1 => fun u => act (input t) (flow t u)

theorem law (t : Nat) : Unitriangular (flow t) := by
  induction t with
  | zero => exact fun _ _ _ _ => rfl
  | succ t ih => exact ih.comp (control _)

theorem roll (n a : Nat) (u : Arithmetic.Tape) :
    flow (68*n+a) u=flow a (flow (68*n) u) := by
  induction a with
  | zero => rfl
  | succ t ih =>
    have f : input (68*n+t)=input t := by
      simp only [input,LampStop.Octave.Half.clock,show (68*n+t)%68=t%68 by omega]
    rw [←Nat.add_assoc]
    simp only [flow,ih,f]

variable {x : Row} {j : Int} {t : Nat}

theorem inputs (h : Border68 x j t) :
    (input t).1=x j ∧ ((input t).1 || (input t).2)=(x j || x (j+1)) := by
  obtain ⟨q,s,a⟩ := Band.Pair.small h
  have u := s 0 (by decide)
  have v := s 1 (by decide)
  simp only [Int.natCast_zero,Int.add_zero,Int.natCast_one] at u v
  simp only [input,←a,u,v]
  exact (by decide : ∀q : Fin 4, (eff q.val).testBit 0=q.val.testBit 0 ∧
    ((eff q.val).testBit 0 || (eff q.val).testBit 1)=(q.val.testBit 0 || q.val.testBit 1)) q

theorem step (h : Border68 (frame x t) j t) :
    Time.west (frame x (t+1)) j=act (input t) (Time.west (frame x t) j) := by
  funext i
  obtain ⟨r,s⟩ := inputs h
  rw [Time.west,HiddenTile.advance,localRule,act]
  congr 1
  match i with
  | 0 =>
    rw [Arithmetic.drive,s]
    congr 2 <;> omega
  | 1 =>
    rw [Arithmetic.drive,r,Time.west]
    congr 2 <;> omega
  | i+2 =>
    rw [Arithmetic.drive,Time.west,Time.west]
    congr 2 <;> omega

theorem physical (h : ∀r<t,Border68 (frame x r) j r) :
    Time.west (frame x t) j=flow t (Time.west x j) := by
  induction t with
  | zero => rw [Ruler.origin];rfl
  | succ t ih =>
    rw [step (h t (Nat.lt_succ_self _)),ih (fun _ l => h _ (by omega)),flow]

def seed : Arithmetic.Tape := fun i => decide (i=0)

theorem front (t : Nat) : Accumulator.Front (flow t seed) (2*t) := by
  induction t with
  | zero => exact ⟨rfl,fun i l => decide_eq_false (by omega)⟩
  | succ t ih =>
    rw [flow,show 2*(t+1)=2*t+2 by omega]
    exact ih.next _

def lap : Transform := fun x => Time.toggle seed (flow 68 (Time.toggle seed x))

theorem laps (m : Nat) :
    iterate lap m Odometer.blank=Time.toggle seed (flow (68*m) seed) := by
  induction m with
  | zero =>
    funext i
    change false=(seed i ^^ seed i)
    simp
  | succ m ih =>
    rw [iterate]
    change lap (iterate lap m Odometer.blank)=_
    rw [ih,lap,Time.twice,Nat.mul_succ,roll]

def dial : Odometer.Clock where
  step := lap
  lawful := by
    unfold lap
    exact ((Time.lawful seed).comp (law 68)).comp (Time.lawful seed)
  bound := fun i => 2*(68*2^i)
  live := by
    intro i
    have a : 0<2^i := Nat.two_pow_pos _
    rw [laps,Time.toggle,(front (68*2^i)).1,seed,decide_eq_false (by omega)]
    rfl

def lens : Transform := fun y => flow 146 (Time.toggle seed y)
theorem lawful : Unitriangular lens := (Time.lawful _).comp (law _)

def seen (m i : Nat) := dial.sample lens m i

theorem concrete (m i : Nat) : seen m i=flow (146+68*m) seed (dial.tap i) := by
  simp only [seen,Odometer.Clock.sample,lens,Odometer.Clock.state,dial]
  rw [laps,Time.twice,Nat.add_comm 146,roll]

theorem atLeast (i : Nat) : i≤dial.tap i := by
  induction i with
  | zero => omega
  | succ i ih => have := dial.grows i;omega

theorem dark {m i : Nat} (h : 2*(146+68*m)<i) : seen m i=false := by
  rw [concrete]
  exact (front _).2 _ (Nat.lt_of_lt_of_le h (atLeast i))

end Rule30.TrackSpool.Quotient.Delay.Spread
