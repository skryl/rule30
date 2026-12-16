import Rule30.QueueVetoStride

/-! For T=h·2^(a+k), the trace at tap k changes after T and
the ray immediately east of it repeats. The next western ray
therefore has (2^(a+k)+1)-st difference equal to the h-cell sum
of the complemented eastern trace. A two-cell gap carries this
identity directly to the next tap. -/
namespace Rule30.QueueVeto.Stride
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)

variable (c : Clock)

def east (k : Nat) (t : Nat) := !frame c.x t (c.tap k+1)
def west (k : Nat) (t : Nat) := !frame c.x t (c.tap k-1)

variable {h a : Nat} (s : c.P=h*2^a)
include s

theorem shift (k t : Nat) : Rightmost
    (frame c.x (t+h*2^(a+k))) (frame c.x t) (c.tap k) := by
  have e := Ruler.front (c.change k) t
  rw [Clock.row,s,←Ruler.add] at e
  rw [Nat.pow_add,←Nat.mul_assoc,Nat.add_comm]
  exact e

theorem cap (k t : Nat) : diff h (east c k) (2^(a+k)) t=false := by
  rw [power,east,east,(shift c s k t).2 (c.tap k+1) (by omega),Bool.xor_self]

theorem adjacent (k : Nat) (u : c.tap (k+1)=c.tap k-1) (t : Nat) :
    diff h (east c (k+1)) (2^(a+k)) t=true := by
  rw [power,east,east,u,Int.sub_add_cancel,Bool.eq_not_of_ne (shift c s k t).1]
  cases frame c.x t (c.tap k) <;> rfl

theorem carry (k : Nat) :
    diff h (west c k) (2^(a+k)+1)=total (east c k) h := by
  let f := diff h (west c k) (2^(a+k))
  have e : (fun t => f t ^^ f (t+1))=east c k := by
    funext t
    unfold f
    rw [power,power,west,west,west,west,east,
      show t+1+h*2^(a+k)=t+h*2^(a+k)+1 by omega,
      HiddenTile.advance c.x t,HiddenTile.advance c.x (t+_),
      Int.sub_add_cancel,show c.tap k-1+2=c.tap k+1 by omega,
      Bool.eq_not_of_ne (shift c s k t).1,(shift c s k t).2 (c.tap k+1) (by omega)]
    exact (by decide : ∀u v r z : Bool, ((!u) ^^ (!v) ^^
      ((!localRule u r z) ^^ (!localRule v (!r) z)))=(!z)) _ _ _ _
  funext t
  rw [←e,sumChange]
  rfl

theorem detect (k : Nat) :
    c.tap (k+1)=c.tap k-1 ↔ diff h (west c k) (2^(a+k+1)) 0=true := by
  rw [power,west,west,Nat.zero_add,Ruler.origin]
  have g := shift c s (k+1) 0
  rw [←Nat.add_assoc,Nat.zero_add,Ruler.origin] at g
  constructor
  · intro e
    rw [e] at g
    rw [Bool.eq_not_of_ne g.1];cases c.x (c.tap k-1) <;> rfl
  intro b
  have u := c.decrease k
  by_cases e : c.tap (k+1)=c.tap k-1
  · exact e
  rw [g.2 _ (by omega),Bool.xor_self] at b
  contradiction

theorem transfer {k d : Nat} (odd : h%2=1)
    (u : ∀t,diff h (east c k) d t=true) (g : c.tap (k+1)=c.tap k-2) (t : Nat) :
    diff h (east c (k+1)) (2^(a+k)+1+d) t=true := by
  have v : east c (k+1)=west c k := by
    funext t
    rw [east,west,g,show c.tap k-2+1=c.tap k-1 by omega]
  rw [v,combine,carry c s,commute,constant h odd true u]

theorem test {k d : Nat} (odd : h%2=1)
    (u : ∀t,diff h (east c k) d t=true) :
    d<2^(a+k) ∧ (c.tap (k+1)=c.tap k-1 ↔ d+1=2^(a+k)) := by
  have b : d<2^(a+k) := by
    by_cases r : 2^(a+k)<d
    · have e := zero (cap c s k) r 0
      rw [u] at e;contradiction
    by_cases r' : 2^(a+k)=d
    · have e := cap c s k 0
      rw [r',u] at e;contradiction
    omega
  refine ⟨b,?_⟩
  rw [detect c s,Nat.pow_succ,show 2^(a+k)*2=2^(a+k)+1+(2^(a+k)-1) by omega,
      combine,carry c s,commute]
  by_cases e : d+1=2^(a+k)
  · rw [show 2^(a+k)-1=d by omega,constant h odd true u];exact iff_of_true rfl e
  have m : d<2^(a+k)-1 := by omega
  rw [constant h odd false (zero u m)]
  exact iff_of_false Bool.false_ne_true e

end Rule30.QueueVeto.Stride
