import Rule30.PentaTollSwiftWakeRulerMark

/-!
A single path serves all widths, inputs and beginnings of observation.
Its lag behind the right front is the number of trailing zeros of the
date minus two. Each positive integer has a unique odd part. At every
date beyond the first three the detector therefore sees the second
raw row repeated exactly at the selected lag and everywhere east.
The path can jump. No cells are changed by observation.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
open Ruler
open Rotor.Front.Pair.Compass.Pulse (dark)
open Rotor.Front.Pair.Compass.DoubleTape (Returns)
set_option Elab.async false
set_option maxHeartbeats 1800000

def zeros (n : Nat) : Nat :=
  if n=0 ∨ n%2=1 then 0 else zeros (n/2)+1
termination_by n
decreasing_by omega

def date (k m : Nat) := 2^k*(2*m+1)+2
def path (t : Nat) : Int := if t≤2 then ↑t+1 else ↑t-↑(zeros (t-2))

def view (x : Row) (s : Int) :=
  x s=true ∧ x (s+5)=false ∧ x (s+6)=false ∧ x (s+7)=true

def alarm (x : Row) (t : Nat) := view (run x t) (path t)

variable {n t : Nat} {x : Row} {b : Int}

theorem count (k m : Nat) : zeros (2^k*(2*m+1))=k := by
  induction k with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul,zeros,if_pos (by omega)]
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_assoc,zeros,if_neg
      (by have := Nat.mul_pos (Nat.two_pow_pos k) (show 0<2*m+1 by omega);omega),
      show 2*(2^k*(2*m+1))/2=2^k*(2*m+1) by omega,ih]

theorem factor (h : 0<n) : ∃ m,n=2^(zeros n)*(2*m+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [zeros]
    split
    · exact ⟨n/2,by rw [Nat.pow_zero,Nat.one_mul];omega⟩
    obtain ⟨m,e⟩ := ih (n/2) (by omega) (by omega)
    exact ⟨m,by rw [Nat.pow_succ,Nat.mul_comm (2^_),Nat.mul_assoc,←e];omega⟩

theorem covered (h : 2<t) : ∃ k m,t=date k m := by
  obtain ⟨m,e⟩ := factor (show 0<t-2 by omega)
  exact ⟨zeros (t-2),m,by unfold date;omega⟩

theorem location (k m : Nat) : path (date k m)=↑(date k m)-↑k := by
  have a := Nat.mul_pos (Nat.two_pow_pos k) (show 0<2*m+1 by omega)
  rw [path,if_neg (by unfold date;omega),date,Nat.add_sub_cancel,count]

theorem returnAt (h : Clear x b) (k : Nat) : Returns x (b-↑k) (2^k) := by
  have a : Returns x b 1 := by
    intro i v
    by_cases u : i=b
    · rw [u];exact (dark h 1).1
    exact ((dark h 1).2 _ (by omega)).trans (h _ (by omega)).symm
  simpa using a.deep k

theorem early (h : Clear x 0) (l : t≤2) : ¬alarm x t := by
  intro g
  have e := g.1
  rw [path,if_pos l,Stream.clearAfter h _ _ (by omega)] at e
  contradiction

theorem repeated (h : Clear x 0) (k m u : Nat) (r : Int) (a : r≤↑k) :
    slot x (2^k*m+u) r=slot x u r :=
  (returnAt h k).repeatAt m u _ (by omega)

theorem fixed (x : Row) (k m : Nat) :
    alarm x (date k m) ↔ mark (slot x (date k m)) k := by
  rw [alarm,view,location,mark]
  simp only [slot,frame]
  rw [show -(↑k:Int)+↑(date k m)=↑(date k m)-↑k by omega,
    show -(↑k-5:Int)+↑(date k m)=↑(date k m)-↑k+5 by omega,
    show -(↑k-6:Int)+↑(date k m)=↑(date k m)-↑k+6 by omega,
    show -(↑k-7:Int)+↑(date k m)=↑(date k m)-↑k+7 by omega]

theorem restored (h : Clear x 0) (k m : Nat) :
    alarm x (date k m) ↔ mark (slot x 2) k := by
  rw [fixed,mark,mark,date,repeated h k _ _ _ (by omega),
    repeated h k _ _ _ (by omega),repeated h k _ _ _ (by omega),
    repeated h k _ _ _ (by omega)]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
