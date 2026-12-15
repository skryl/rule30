import Rule30.DoubleRelayGuardDigit

/-!
Every signed digit receives the high bit written by its predecessor.
Opening digits zero or one give an arbitrary-precision conditional
binary decrement, with each physical sign serving as the next borrow.
-/
namespace Rule30.Two.Feedback.Five.OutPort
open Routing.Op Recurrent

def tape : List Digit → Row → Row
  | [],y => y
  | d::ds,y => load d (tape ds y)

def front (x : Row) (n : Nat) : Row := fun i => run x (13*n) (i-9*n)
def bit (a : Nat) : Digit := ⟨a%2,by omega⟩
def binary (a : Nat) : Nat → List Digit
  | 0 => []
  | k+1 => bit a::binary (a/2) k

def opening (x : Row) : Nat → Nat
  | 0 => 0
  | k+1 => opened x+2*opening (step x) k
def closing (x : Row) : Nat → Nat
  | 0 => 0
  | k+1 => digit (close x)%2+2*closing (step x) k

structure Armed (x : Row) (ds : List Digit) (y : Row) : Prop where
  base : LeftEq x (tape ds y)
  guard : x 1=true

variable {x y : Row} {d : Digit} {ds rs : List Digit} {a k : Nat}

theorem frontZero (x : Row) : front x 0=x := by funext i;simp [front,run]

theorem frontStep (x : Row) (k : Nat) : front x (k+1)=front (step x) k := by
  funext i
  unfold front step
  rw [translate,← run_add,show 13*(k+1)=13+13*k by omega]
  congr 1;omega

theorem Armed.next (v : Armed x (d::ds) y) :
    Armed (step x) ds y ∧ step x 0=sign d (x 0) := by
  obtain ⟨l,b,g⟩ := sendDigit (a:=d) (y:=tape ds y) v.base v.guard
  exact ⟨⟨l,g⟩,b⟩

theorem Armed.read (v : Armed x (d::ds) y) :
    opened x=d.val ∧ digit (close x)=minus d (x 0) ∧
    Written (close x) (tape ds y) (sign d (x 0)) :=
  write (a:=d) v.base v.guard

theorem Armed.drop (v : Armed x (ds++rs) y) : Armed (front x ds.length) rs y := by
  induction ds generalizing x with
  | nil => rw [List.length_nil,frontZero];exact v
  | cons d ds ih =>
    rw [List.cons_append] at v
    rw [List.length_cons,frontStep];exact ih v.next.1

theorem Armed.finish (v : Armed x ds y) :
    LeftEq (front x ds.length) y ∧ front x ds.length 1=true := by
  have f := Armed.drop (ds:=ds) (rs:=[]) (by rw [List.append_nil];exact v : Armed x (ds++[]) y)
  exact ⟨f.base,f.guard⟩

def changed (x : Row) := Ruler.frame (toggle (close x) 4) 2

theorem Armed.force (v : Armed x (d::ds) y) :
    Armed (changed x) ds y ∧ changed x 0=(!step x 0) := by
  obtain ⟨f,b,g⟩ := v.read.2.2.flip.send
  rw [v.next.2]
  exact ⟨⟨f,g⟩,b⟩

theorem length (a k : Nat) : (binary a k).length=k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [binary,List.length_cons,ih]

private theorem unit (a : Nat) (q : Bool) :
    minus (bit a) q%2+q.toNat=a%2+2*(sign (bit a) q).toNat ∧
    sign (bit a) q=(q && decide (a%2=0)) := by
  rcases (show a%2=0 ∨ a%2=1 by omega) with e|e <;>
    cases q <;> simp [sign,minus,bit,e,Bool.toNat]

theorem subtract (v : Armed x (binary a k) y) (l : a<2^k) :
    opening x k=a ∧
    front x k 0=(x 0 && decide (a=0)) ∧
    closing x k+(x 0).toNat=a+2^k*(front x k 0).toNat := by
  induction k generalizing a x with
  | zero =>
    rw [Nat.pow_zero] at l
    simp [show a=0 by omega,frontZero,opening,closing]
  | succ k ih =>
    rw [binary] at v
    rw [Nat.pow_succ] at l
    obtain ⟨b,c,e⟩ := ih v.next.1 ((Nat.div_lt_iff_lt_mul (by decide)).mpr l)
    have g := (unit a (x 0)).1
    rw [← v.next.2] at g
    rw [opening,closing,frontStep,v.read.1,v.read.2.1,b,Nat.pow_succ]
    refine ⟨by change a%2+2*(a/2)=a;omega,?_,?_⟩
    · rw [c,v.next.2,(unit _ _).2,Bool.and_assoc]
      have f : (decide (a%2=0) && decide (a/2=0))=decide (a=0) := by
        apply Bool.eq_iff_iff.mpr;simp;omega
      rw [f]
    rw [Nat.mul_comm (2^k),Nat.mul_assoc]
    omega

theorem terminal (v : Armed x (binary a k) y) (l : a<2^k) :
    LeftEq (front x k) y ∧ front x k 0=(x 0 && decide (a=0)) ∧ front x k 1=true := by
  have f := v.finish
  rw [length] at f
  exact ⟨f.1,(subtract v l).2.1,f.2⟩

theorem reroute (v : Armed x (d::binary a k) y) (l : a<2^k) :
    let u := step x
    let w := changed x
    opening u k=a ∧ opening w k=a ∧
    w 0=(!u 0) ∧
    closing u k+(u 0).toNat=a+2^k*(front u k 0).toNat ∧
    closing w k+(w 0).toNat=a+2^k*(front w k 0).toNat ∧
    (front u k 0≠front w k 0 ↔ a=0) := by
  obtain ⟨p,q⟩ := v.force
  obtain ⟨a1,b1,c1⟩ := subtract v.next.1 l
  obtain ⟨a2,b2,c2⟩ := subtract p l
  refine ⟨a1,a2,q,c1,c2,?_⟩
  rw [b1,b2,q]
  cases step x 0 <;> simp

end Rule30.Two.Feedback.Five.OutPort
