import Rule30.CompassTurnQuartet

/-!
Commands begin at a subsequence of the earlier Gray launches.
The two candidate exits are fixed as soon as the address is known.
The same two sample offsets before each exit will test it.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Turn
open Gray (Words state index)
open Tally (stamp rank)

def stretch (n : Nat) := 9*n+8
def clock (n : Nat) := rank (stretch n)
def unit (j : Nat) := 2^(j+1)
def base (j : Nat) := clock (2^j)-16*unit j
def date (n j p r : Nat) := clock (trial n j p)-16*unit j+unit j*r

theorem stretch_eq (n : Nat) : stretch n+1=9*(n+1) := by unfold stretch;omega

theorem difference (n d : Nat) :
    clock (n+d)=clock n+9*d*(2*(2*(9*(n+1))+9*d)+1) := by
  simp only [clock,rank,stretch_eq]
  rw [show 9*(n+d+1)=9*(n+1)+9*d by omega,Tally.difference]

theorem monotone {a b : Nat} (h : a≤b) : clock a+(b-a)≤clock b := by
  have e := difference a (b-a)
  rw [Nat.add_sub_of_le h] at e
  have p := Nat.le_mul_of_pos_right (9*(b-a)) (show 0<2*(2*(9*(a+1))+9*(b-a))+1 by omega)
  omega

theorem room (n : Nat) : clock n+32*(n+1)<clock (n+1) := by
  rw [difference]
  omega

theorem bound (j : Nat) : 16*unit j≤clock (2^j) := by
  have p := Nat.two_pow_pos j
  have h := room (2^j-1)
  rw [Nat.sub_add_cancel p] at h
  rw [unit,Nat.pow_succ]
  omega

theorem available {n j : Nat} (h : j=index n) (p : Nat) :
    clock n+16*unit j<clock (trial n j p) := by
  have f := Nat.le_of_dvd (show 0<n+1 by omega) ((Gray.reached n j).mpr (Nat.le_of_eq h))
  have u := monotone (show n+1≤trial n j p by unfold trial;omega)
  have v := room n
  rw [unit,Nat.pow_succ]
  omega

def count (n j p : Nat) := n/2^(j+1)+p

theorem locate {n j : Nat} (h : j=index n) (p : Nat) :
    trial n j p=2^j+unit j*count n j p := by
  rw [trial,starts h,count,unit,Nat.mul_add (2^(j+1)),Nat.mul_succ,←Nat.mul_assoc,←Nat.pow_succ]
  ac_rfl

/-- A step of one unit in the input of clock is an odd multiple of
one unit in its output. This multiple is one modulo four. -/
theorem translate (j d : Nat) : ∃ k, k%4=d%4 ∧
    clock (2^j+unit j*d)=clock (2^j)+unit j*k := by
  let z := 9*(2^j+1)+9*(2^j*d)
  have v : 2*(2*(9*(2^j+1))+9*(unit j*d))+1=4*z+1 := by
    unfold z unit
    rw [Nat.pow_succ',Nat.mul_assoc]
    omega
  refine ⟨9*d*(4*z+1),?_,?_⟩
  · rw [Nat.mul_mod,show (4*z+1)%4=1 by omega,Nat.mul_one,Nat.mod_mod]
    omega
  rw [difference,v,←Nat.mul_assoc (unit j),Nat.mul_left_comm 9]

theorem aligned {n j : Nat} (h : j=index n) (p : Nat) :
    ∃ k, k%4=count n j p%4 ∧ ∀ r, date n j p r=base j+unit j*(k+r) := by
  obtain ⟨k,e,f⟩ := translate j (count n j p)
  refine ⟨k,e,?_⟩
  intro r
  rw [date,locate h,f,base,Nat.mul_add]
  have := bound j
  omega

theorem dates {n j : Nat} (h : j=index n) (p : Nat)
    {a b : Nat} (lo : a<b) (hi : b≤11) :
    clock n<date n j p a ∧ date n j p a<date n j p b ∧
      date n j p b<clock (trial n j p) := by
  have pos := Nat.two_pow_pos (j+1)
  have u := available h p
  have f := Nat.mul_lt_mul_of_pos_left lo pos
  have g := Nat.mul_lt_mul_of_pos_left (show b<16 by omega) pos
  rw [Nat.mul_comm (2^(j+1)) 16] at g
  unfold date unit at *
  omega

end Rule30.Rotor.Front.Pair.Compass.Turn
