import Rule30.DoubleMachine
import Rule30.RayPeriod

/-!
At 1,024 ticks ray one flips with all higher rays restored, and
at 512 ticks ray two does the same. Hence their degrees in time
are bounded by 1,024 and 512. This improves the joint return time
of the controller and its first 128 memory rays.
-/
namespace Rule30.Double
open Ruler Transit.Time RayPeriod
open Rotor.Front.Pair.Compass.Switch (Strip)

private theorem anti {x : Row} {j : Int} {h : Nat}
    (flip : Rightmost (frame x (2^h)) x j) : Degree (ray x j) (2^h) := by
  have e (t : Nat) : diff (ray x j) (2^h) t=true := by
    rw [frobenius,ray,ray,Nat.add_comm,add]
    exact (show ∀ a b : Bool, a≠b → (a ^^ b)=true by decide) _ _ (front flip t).1
  intro t
  rw [diff,change,e,e]
  rfl

private theorem phases (u : Port) :
    let a := (iterateSource Port.next u 16).code
    let b := (iterateSource Port.next u 8).code
    a.testBit 1≠u.code.testBit 1 ∧ a >>> 2=u.code >>> 2 ∧
    b.testBit 2≠u.code.testBit 2 ∧ b >>> 3=u.code >>> 3 := by
  revert u
  apply Port.all
  decide +kernel

private theorem critical {x y : Row} {p : Int} {u v : Nat} (n : Nat)
    (h : Strip x p u) (k : Strip y p v)
    (a : u.testBit n≠v.testBit n) (b : u >>> (n+1)=v >>> (n+1)) :
    Rightmost x y (p+n) := by
  constructor
  · rw [h n,k n];exact a
  intro j hj
  obtain ⟨d,rfl⟩ : ∃ d : Nat, j=p+↑(n+1+d:Nat) := ⟨(j-p-n-1).toNat,by omega⟩
  rw [h,k,← Nat.testBit_shiftRight,b,Nat.testBit_shiftRight]

theorem Mask.tail {x : Row} {p : Int} (m : Mask.Table) (s : State)
    (h : Strip x p (Mask.code m s)) : Tail x p 11 510 := by
  have e := h.after 2048
  rw [Mask.code_period] at e
  obtain ⟨a,b,c,d⟩ := phases (Mask.port m s)
  have u : Degree (ray x (p+1)) 1024 := anti (h:=10)
    (critical 1 (Port.later (u:=Mask.port m s) h 16) h a b)
  have v : Degree (ray x (p+2)) 512 := anti (h:=9)
    (critical 2 (Port.later (u:=Mask.port m s) h 8) h c d)
  refine ⟨RayPeriod.periodic ?_,1024+512+1,by decide,?_⟩
  · intro j hj
    obtain ⟨k,rfl⟩ : ∃ k : Nat, j=p+↑k := ⟨(j-p).toNat,by omega⟩
    exact (e k).trans (h k).symm
  · have f := u.or v
    rw [← RayPeriod.update] at f
    exact f.up

/-- The same period works with any data behind the port. -/
theorem Mask.cycle {x : Row} {p : Int} (m : Mask.Table) (s : State)
    (h : Strip x p (Mask.code m s)) (k : Nat) (le : k≤510)
    (t : Nat) (j : Int) (l : p-2*k≤j) :
    frame x (t+2^(11+k)) j=frame x t j := by
  have a := Mask.tail m s h
  rw [show 510=510-k+k by omega] at a
  exact (Tail.pairs k a).returns j l t

end Rule30.Double
