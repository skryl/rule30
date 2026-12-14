import Rule30.TransitJunctionTrain
import Rule30.TransitJunctionProgram

/-!
Three neighboring cells cannot all be consecutive carry rays at an
even clock. The first two would run through the four input pairs,
so the XOR of the four observations immediately below them would
alternate at each tick. Over an even period this precludes the next
doubling. Thus either the first or the second ray has a spare site.
-/
namespace Rule30.Transit.Router
open Ruler
open HeadContact (Train)

theorem update (x : Row) (t : Nat) (j : Int) :
    frame x (t+1) j=(frame x t j ^^ (frame x t (j+1) || frame x t (j+2))) := by
  rw [add]
  change localRule (frame x t (j+1-1)) (frame x t (j+1)) (frame x t (j+1+1))=_
  rw [Int.add_sub_cancel,show j+1+1=j+2 by omega]
  rfl

theorem twice (e : Train) (i : Nat) : e.spacing (i+1)=e.spacing i+e.spacing i := by
  rw [Train.spacing,Train.spacing,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two]

theorem alternating {u : Nat → Bool} (a : ∀ t, u (t+1)= !u t) :
    ∀ t, u t=(u 0 ^^ Junction.odd t) := by
  intro t
  induction t with
  | zero => simp [Junction.odd]
  | succ t ih =>
    rw [a,ih,Junction.next]
    exact (show ∀ a b : Bool, (!(a ^^ b))=(a ^^ !b) by decide) _ _

private def four (x : Row) (j : Int) (p t : Nat) :=
  frame x t j ^^ frame x (t+p) j ^^ frame x (t+p+p) j ^^ frame x (t+p+p+p) j

private theorem toggle (e : Train) (i : Nat)
    (pair : e.ray (i+1)=e.ray i-1) (t : Nat) :
    four e.seed (e.ray i-2) (e.spacing i) (t+1)=
      !four e.seed (e.ray i-2) (e.spacing i) t := by
  have a : frame e.seed (t+e.spacing i) (e.ray i)= !frame e.seed t (e.ray i) :=
    (Junction.rays e).flip i t
  have b (t : Nat) :
      frame e.seed (t+e.spacing i+e.spacing i) (e.ray i-1)=
        !frame e.seed t (e.ray i-1) := by
    rw [Nat.add_assoc,← twice,← pair]
    exact (Junction.rays e).flip _ _
  have c (t : Nat) :
      frame e.seed (t+e.spacing i+e.spacing i) (e.ray i)=frame e.seed t (e.ray i) := by
    rw [Nat.add_assoc,← twice]
    exact ((Junction.rays e).shift _ _).2 _ (by omega)
  rw [four,four,show t+1+e.spacing i=t+e.spacing i+1 by omega,
    show t+e.spacing i+1+e.spacing i=t+e.spacing i+e.spacing i+1 by omega,
    show t+e.spacing i+e.spacing i+1+e.spacing i=t+e.spacing i+e.spacing i+e.spacing i+1 by omega,
    update,update,update,update,show e.ray i-2+1=e.ray i-1 by omega,
    show e.ray i-2+2=e.ray i by omega,b (t+e.spacing i),b t,c (t+e.spacing i),c t,a]
  exact (show ∀ u v w z a b c : Bool,
    (u ^^ (b || a) ^^ (v ^^ (c || !a)) ^^ (w ^^ (!b || a)) ^^ (z ^^ (!c || !a)))=
    !(u ^^ v ^^ w ^^ z) by decide) _ _ _ _ _ _ _

theorem space (e : Train) (i : Nat) (even : e.spacing i%2=0)
    (pair : e.ray (i+1)=e.ray i-1) : e.ray (i+2)<e.ray (i+1)-1 := by
  have a := alternating (toggle e i pair) (e.spacing i)
  rw [Junction.odd,even,decide_eq_false (by decide : ¬0=1),Bool.xor_false,
    four,four,Nat.zero_add,origin] at a
  have c : frame e.seed (e.spacing (i+2)) (e.ray i-2)=e.seed (e.ray i-2) := by
    rw [twice e (i+1),twice e i,← Nat.add_assoc]
    exact (show ∀ u v w z r : Bool, (u ^^ v ^^ w ^^ z)=(r ^^ u ^^ v ^^ w) →
      z=r by decide) _ _ _ _ _ a
  have v : e.ray (i+2)<e.ray (i+1) := (Junction.rays e).lower (i+1)
  have n : e.ray (i+2)≠e.ray i-2 := by
    intro h
    rw [← h] at c
    exact (Junction.rays e (i+2)).1 c
  omega

structure Base where
  e : Train
  z : Nat
  clock : e.period=2^(z+1)

namespace Base
variable (s : Base)

def i := if s.e.ray 1<s.e.ray 0-1 then 0 else 1
def j := s.e.ray s.i
def q := s.j-1
def p := s.e.spacing s.i

theorem small : s.i≤1 := by unfold i;split <;> decide

theorem gap : s.e.ray (s.i+1)<s.q := by
  have a : s.e.ray 1<s.e.ray 0 := (Junction.rays s.e).lower 0
  have b : s.e.spacing 0%2=0 := by rw [Train.spacing,s.clock,Nat.pow_succ];omega
  unfold q j i
  split
  · assumption
  next h => exact space s.e 0 b (by change s.e.ray 1=s.e.ray 0-1;omega)

theorem power : s.p=2^(s.z+s.i+1) := by
  rw [p,Train.spacing,s.clock,← Nat.pow_add,show s.z+1+s.i=s.z+s.i+1 by omega]

theorem positive : 0<s.p := s.e.positive _

theorem even : s.p%2=0 := by rw [s.power,Nat.pow_succ];omega

theorem length : s.p=s.e.period ∨ s.p=2*s.e.period := by
  have h := s.small
  unfold p Train.spacing
  rcases show s.i=0 ∨ s.i=1 by omega with a|a <;> rw [a] <;> simp [Nat.mul_comm]

theorem below : s.j<s.e.site := by
  have a := (s.e.bounds s.i).1
  unfold j Train.ray
  omega

end Base
end Rule30.Transit.Router
