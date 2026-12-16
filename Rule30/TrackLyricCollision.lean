import Rule30.CompassQueueBody
import Rule30.Cascade

/-! Why mere phase filtering of the undelayed optional calendar
cannot be a uniform short-queue test. These are arithmetic claims
about the generic calendar, not a restriction on the latch image. -/
namespace Rule30.TrackLyric.Slew
open Rotor.Front.Pair.Compass
open Queue (body)
set_option Elab.async false
set_option maxHeartbeats 500000

theorem cancel {a b p : Nat} (h : a%p=(a+b)%p) : p∣b := by
  have y := Nat.mod_add_div (a+b) p
  have z := Nat.mod_add_div a p
  rw [←h] at y
  refine ⟨(a+b)/p-a/p,?_⟩
  rw [Nat.mul_sub]
  omega

theorem suffix (p : Nat) (h : 0<p) :
    ∃n,11≤n ∧ n%8=0 ∧ ∀r,48*p≤r → p∣2^r*body (List.replicate n true) := by
  let w (i : Nat) := List.replicate (16*i) true
  obtain ⟨i,j,l,b,e⟩ := Cascade.duplicate p (fun i => body (w i)%p)
    (fun _ => Nat.mod_lt _ h)
  have eq : w j=w i++w (j-i) := by
    unfold w
    rw [List.replicate_append_replicate,show 16*i+16*(j-i)=16*j by omega]
  change body (w i)%p=body (w j)%p at e
  rw [eq,Queue.append] at e
  have y := cancel e
  rw [show (w i).length=16*i by simp [w]] at y
  refine ⟨16*(j-i),by omega,by omega,?_⟩
  intro r room
  rw [show r=(r-3*(16*i))+3*(16*i) by omega,Nat.pow_add,Nat.mul_assoc]
  exact Nat.dvd_trans y (Nat.dvd_mul_left _ _)

theorem collision (p : Nat) (h : 0<p) :
    ∃n,11≤n ∧ n%8=0 ∧ ∀r,48*p≤r → ∀w : List Bool,
      (2^r*(body (w++List.replicate n true)+1))%p=(2^r*(body w+1))%p := by
  obtain ⟨n,l,b,v⟩ := suffix p h
  refine ⟨n,l,b,?_⟩
  intro r a w
  rw [Queue.append,Nat.add_right_comm _ _ 1,Nat.mul_add,
    Nat.mul_left_comm (2^r) (2^(3*w.length))]
  obtain ⟨d,e⟩ := Nat.dvd_trans (v r a) (Nat.dvd_mul_left _ (2^(3*w.length)))
  rw [e,Nat.add_mul_mod_self_left]

end Rule30.TrackLyric.Slew
