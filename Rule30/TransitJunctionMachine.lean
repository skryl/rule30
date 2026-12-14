import Rule30.TransitJunctionNetwork
import Rule30.TransitJunctionState

/-!
Encode a complete record by a finite phase of a scanner. The whole
row advances exactly. Every requested high precision is recoverable
from the current row, without the launch number.
-/
namespace Rule30.Transit.Junction
open Ruler Panel
open HeadContact (Train Reaches Stops probe write)

def encode (e : Train) (i : Nat) (f : Test) (q : State) : Row :=
  frame e.seed (day e i (q.rank f))

def recover (e : Train) (i : Nat) (f : Test) (x : Row) (m : Nat) :=
  State.number f ((train e i).count x (3+m))

def trim (q : State) (m : Nat) : State := ⟨q.u,q.h%2^m⟩

variable (e : Train) (i : Nat) (f : Test) (q : State)

theorem trim_rank (m : Nat) : q.rank f%2^(3+m)=(trim q m).rank f := by
  let r := 4*q.u.b.toNat+2*q.u.a.toNat+(!q.bit f).toNat
  have le : r<8 := by
    unfold r
    have a (b : Bool) : b.toNat≤1 := by cases b <;> decide
    have := a q.u.a
    have := a q.u.b
    have := a (!q.bit f)
    omega
  have a := Nat.mod_lt q.h (Nat.two_pow_pos m)
  have b : 8*(q.h%2^m)+r<2^(3+m) := by rw [Nat.pow_add];omega
  have c : q.rank f=8*(q.h%2^m)+r+2^(3+m)*(q.h/2^m) := by
    rw [Nat.pow_add,Nat.mul_assoc]
    have d := Nat.mod_add_div q.h (2^m)
    unfold State.rank
    dsimp only [r]
    omega
  rw [c,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b]
  simp [trim,State.rank,State.bit,r,Nat.add_assoc]

theorem current (m : Nat) : recover e i f (encode e i f q) m=trim q m := by
  rw [recover,encode,decode,trim_rank,State.restored]

theorem forever (m : Nat) :
    frame (encode e i f q) (day e i m)=encode e i f (q.iter f m) := by
  rw [encode,whole,encode,State.iter,State.complete_rank]

theorem advance :
    frame (encode e i f q) (day e i 1)=encode e i f (q.step f) := by
  rw [encode,whole,encode,State.increment]

theorem at_launch : encode e i f (q.step f)=frame e.seed (launch e i (q.rank f)) := by
  rw [encode,State.increment,launch]

theorem finite {b j : Int} (stop : ∀ k>b, e.seed k=false)
    (out : j<e.site-2*↑(day e i (q.rank f)) ∨ b<j) : encode e i f q j=false := by
  rw [encode]
  rcases out with l|u
  · rw [frame]
    exact (e.start.after _).2 _ (by omega)
  generalize day e i (q.rank f)=t
  induction t generalizing j with
  | zero => rw [origin];exact stop _ u
  | succ n ih =>
    rw [add]
    change localRule (frame e.seed n (j+1-1)) (frame e.seed n (j+1))
      (frame e.seed n (j+1+1))=false
    rw [ih (by omega),ih (by omega),ih (by omega)];rfl

theorem high_access (k : Nat) :
    Reaches (encode e i f (q.step f)) e.site (e.distance (i+(3+k))) ↔
      q.carry f=true ∧ 2^k ∣ q.h+1 := by
  rw [at_launch,reached,State.upper]

namespace Site
variable {e : Train} {i : Nat} (s : Site e i)

theorem machine :
    let n := q.rank f
    let a := day e i n
    let x := encode e i f q
    let y := encode e i f (q.step f)
    read (frame x (s.loadAt f n-a)) (e.ray i+3)=q.u ∧
    frame x (s.releaseAt f n-a) (e.ray i)=q.bit f ∧
    probe y e.site (e.distance i)=q.bit f ∧
    (Stops y e.site (e.distance i) ↔ q.bit f=true) ∧
    (Reaches y e.site (e.distance (i+1)) ↔ q.bit f=false) ∧
    write y e.site (e.distance i)= !q.bit f := by
  let n := q.rank f
  have t := s.issued_before f n
  have eq : (!odd n)=q.bit f := by rw [show n=q.rank f by rfl,q.digit,Bool.not_not]
  have a := s.decision f n
  have b := s.issued f n
  rw [eq] at b
  dsimp only at a
  rw [b] at a
  dsimp only
  rw [at_launch,encode,← add,← add,Nat.add_sub_of_le (Nat.le_of_lt t.1),
    Nat.add_sub_of_le (show day e i n≤s.releaseAt f n by omega),(s.evaluation f _).1,q.load]
  exact ⟨rfl,b,a.2.1,a.2.2.1,a.2.2.2.1,by
    rw [HeadContact.write,← add];exact a.2.2.2.2⟩

end Site
end Rule30.Transit.Junction
