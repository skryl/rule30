import Rule30.CompassDuplexInverse

/-!
Every signed page is a finite modification of two fixed periodic
backgrounds. Moving one page forward takes exactly 310 ticks, with
the entire six-cell gate visible inside each transition.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duplex
open Ruler

def page (b e : Bool) : Int → Row
  | .ofNat n => frame (seed b e) (310*n)
  | .negSucc n => earlier (seed b e) (310*(n+1))

def cut : Int → Int
  | .ofNat n => -40-1182*(n:Int)
  | .negSucc n => -40-67488*↑(n+1:Nat)

theorem page.pos (b e : Bool) (n : Nat) : page b e n=frame (seed b e) (310*n) := rfl

theorem page.zero (b e : Bool) : page b e 0=seed b e := by
  rw [show (0:Int)=↑(0:Nat) by rfl,page.pos,Nat.mul_zero,origin]

theorem page.neg (b e : Bool) (n : Nat) :
    page b e (-↑n)=earlier (seed b e) (310*n) := by
  cases n with
  | zero => rw [Int.natCast_zero,Int.neg_zero,page.zero,Nat.mul_zero,earlier]
  | succ n => rfl

theorem rail.returns (n : Nat) : rail (310*n)=rail 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,rail.period,ih]

theorem page.east (b e : Bool) (z : Int) : East (page b e z) 0 := by
  cases z with
  | ofNat n => exact ((seed.armed b e).always n).east
  | negSucc n =>
    have h := earlier.east (seed.armed b e).east (310*(n+1))
    unfold East at h
    rw [show 309*(310*(n+1))=310*(309*(n+1)) by omega,rail.returns] at h
    exact h

theorem page.west (b e : Bool) (z : Int) : West (page b e z) (cut z) 0 := by
  cases z with
  | ofNat n =>
    intro i
    change frame (seed b e) (310*n) (-40-1182*↑n-i)=_
    rw [frame,show (-40:Int)-1182*↑n-i+↑(310*n:Nat)= -↑(40+i+872*n:Nat) by omega,
      (seed.starts b e).fixed,Clock.spin]
  | negSucc n =>
    intro i
    have h := (seed.west b e).earlier (seed.armed b e).east (310*(n+1)) (i+218*(n+1))
    rw [show (-40:Int)-217*↑(310*(n+1):Nat)-↑(i+218*(n+1):Nat)=
      -40-67488*↑(n+1:Nat)-i by omega,← Nat.add_assoc,Clock.reversed] at h
    exact h

theorem page.succ (b e : Bool) (z : Int) : frame (page b e z) 310=page b e (z+1) := by
  by_cases h : 0≤z
  · obtain ⟨n,rfl⟩ : ∃ n : Nat, z=n := ⟨z.toNat,by omega⟩
    rw [show (n:Int)+1=↑(n+1:Nat) by omega,page.pos,page.pos,Nat.mul_succ,add]
  obtain ⟨n,rfl⟩ : ∃ n : Nat, z= -↑(n+1:Nat) := ⟨(-z-1).toNat,by omega⟩
  rw [show -(↑(n+1:Nat):Int)+1= -↑n by omega,page.neg,page.neg,
    show 310*(n+1)=310+310*n by omega,earlier.after (seed.armed b e).east]

theorem page.after (b e : Bool) (z : Int) (n : Nat) :
    frame (page b e z) (310*n)=page b e (z+n) := by
  induction n with
  | zero => rw [Nat.mul_zero,origin,Int.natCast_zero,Int.add_zero]
  | succ n ih =>
    rw [Nat.mul_succ,add,ih,page.succ,show z+↑n+1=z+↑(n+1:Nat) by omega]

theorem page.armed (b e : Bool) (z : Int) : Armed (page b e z) := by
  refine ⟨east _ _ _,?_⟩
  let n := (-z).toNat
  have a : page b e (z+n) 8=true := by
    obtain ⟨m,h⟩ : ∃ m : Nat, z+n=m := ⟨(z+n).toNat,by unfold n;omega⟩
    rw [h,page.pos]
    exact ((seed.armed b e).always m).enable
  have g := Four.toggle (x:=page b e z) (y:=rail 0) (i:=8) (east _ _ _) (310*n)
  rw [page.after,rail.evolve,rail.returns,a] at g
  simpa using g.symm

theorem page.next (b e : Bool) (z : Int) :
    raw (page b e (z+1))=(raw (page b e z)).advance := by
  rw [← page.succ,(page.armed b e z).round]

def world (b e : Bool) (z : Int) : Row := fun j => page b e z (j-310*z)

theorem world.zero (b e : Bool) : world b e 0=seed b e := by
  funext j
  rw [world,page.zero,show j-310*0=j by omega]

theorem world.east (b e : Bool) (z : Int) : ∀ i : Nat,
    world b e z (9+310*z+i)=rail 0 (9+i) := by
  intro i
  rw [world,show (9:Int)+310*z+i-310*z=9+i by omega,page.east b e z _ (by omega)]

theorem world.west (b e : Bool) (z : Int) :
    West (world b e z) (cut z+310*z) 0 := by
  intro i
  rw [world,show cut z+310*z-i-310*z=cut z-i by omega,page.west]

theorem world.at (b e : Bool) (z : Int) (t : Nat) (j : Int) :
    run (world b e z) t j=frame (page b e z) t (j-310*z-t) := by
  rw [frame,Int.sub_add_cancel]
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    simp only [run,Rule30.step,ih]
    rw [show j-1-310*z=j-310*z-1 by omega,show j+1-310*z=j-310*z+1 by omega]

theorem world.after (b e : Bool) (z : Int) (n : Nat) :
    run (world b e z) (310*n)=world b e (z+n) := by
  funext j
  rw [world.at,page.after,world,show j-310*z-↑(310*n:Nat)=j-310*(z+n) by omega]

theorem world.pos (b e : Bool) (n : Nat) : world b e n=run (seed b e) (310*n) := by
  rw [← world.zero b e,world.after,Int.zero_add]

end Rule30.Rotor.Front.Pair.Compass.Duplex
