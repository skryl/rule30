import Rule30.CompassFourInverse

/-!
Integer-indexed rows. A page is centered at the current controller.
In the world coordinates the origin is the controller position of
page zero. Advancing by 512 ticks adds one to the index in either
description. No cell edits or resets are used.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Signed
open Ruler
open Counter (key)

def page : Int → Row
  | .ofNat n => frame base (512*n)
  | .negSucc n => earlier base (512*(n+1))

def cut : Int → Int
  | .ofNat n => -1-636*(n:Int)
  | .negSucc n => -1-29*↑(256*(n+1):Nat)

theorem page.natural (n : Nat) : page n=frame base (512*n) := rfl

theorem page.zero : page 0=base := by
  rw [show (0:Int)=↑(0:Nat) by rfl,page.natural,Nat.mul_zero,origin]

theorem page.past (n : Nat) : page (-↑n)=earlier base (512*n) := by
  cases n with
  | zero => rw [Int.natCast_zero,Int.neg_zero,page.zero,Nat.mul_zero,earlier]
  | succ n => rfl

theorem page.east (z : Int) : East (page z) := by
  cases z with
  | ofNat n => exact base.east.after _
  | negSucc n => exact earlier.east base.east _

theorem page.west (z : Int) : West (page z) (cut z) := by
  cases z with
  | ofNat n => exact westAfter _
  | negSucc n =>
    rw [page,cut,show 512*(n+1)=2*(256*(n+1)) by omega]
    exact base.west.earlier base.east _

theorem page.succ (z : Int) : frame (page z) 512=page (z+1) := by
  by_cases h : 0≤z
  · obtain ⟨n,rfl⟩ : ∃ n : Nat, z=n := ⟨z.toNat,by omega⟩
    rw [show (n:Int)+1=↑(n+1:Nat) by omega,page.natural,page.natural,Nat.mul_succ,add]
  obtain ⟨n,rfl⟩ : ∃ n : Nat, z= -↑(n+1:Nat) := ⟨(-z-1).toNat,by omega⟩
  rw [show -(↑(n+1:Nat):Int)+1= -↑n by omega,page.past,page.past,
    show 512*(n+1)=512+512*n by omega,earlier.after base.east]

theorem page.after (z : Int) (n : Nat) :
    frame (page z) (512*n)=page (z+n) := by
  induction n with
  | zero => rw [Nat.mul_zero,origin,Int.natCast_zero,Int.add_zero]
  | succ n ih =>
    rw [Nat.mul_succ,add,ih,page.succ,show z+↑n+1=z+↑(n+1:Nat) by omega]

private theorem wraps (n : Nat) : orbit key start n=orbit key start (n%16) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n<16
    · rw [Nat.mod_eq_of_lt h]
    obtain ⟨u,rfl⟩ : ∃ u : Nat, n=u+16 := ⟨n-16,by omega⟩
    rw [orbit.add,period,ih u (by omega),show (u+16)%16=u%16 by omega]

theorem page.ready (z : Int) : Ready (page z) key (orbit key start (z%16).toNat) := by
  have f (m : Int) (hm : 0≤m) : Ready (page m) key (orbit key start (m%16).toNat) := by
    obtain ⟨n,rfl⟩ : ∃ n : Nat, m=n := ⟨m.toNat,by omega⟩
    rw [page.natural,show ((↑n:Int)%16).toNat=n%16 by omega,← wraps]
    exact controller _
  let n := (-z).toNat
  let p := (z%16).toNat
  have eq : ∀ j≥0, page z j=page p j := by
    apply reverse (page.east _) (page.east _) (512*n)
    rw [page.after,page.after]
    have a := f (z+n) (by unfold n;omega)
    have b := f (p+n) (by omega)
    rw [show ((p:Int)+n)%16=(z+n)%16 by unfold p;omega] at b
    intro j hj
    simpa only [Int.toNat_of_nonneg hj] using (a j.toNat).trans (b j.toNat).symm
  intro i
  rw [eq i (by omega),page.natural]
  exact controller p i

def world (z : Int) : Row := fun j => page z (j-512*z)

theorem world.zero : world 0=base := by
  funext j
  rw [world,page.zero,show j-512*0=j by omega]

theorem world.east (z : Int) : ∀ j≥54+512*z, world z j=false :=
  fun _ _ => page.east _ _ (by omega)

theorem world.west (z : Int) : West (world z) (cut z+512*z) := by
  intro i
  rw [world,show cut z+512*z-i-512*z=cut z-i by omega]
  exact page.west _ i

theorem world.shift (z : Int) (t : Nat) (j : Int) :
    run (world z) t j=run (page z) t (j-512*z) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    simp only [run,step,ih]
    rw [show j-1-512*z=j-512*z-1 by omega,show j+1-512*z=j-512*z+1 by omega]

theorem world.at (z : Int) (t : Nat) (j : Int) :
    run (world z) t j=frame (page z) t (j-512*z-t) := by
  rw [world.shift,frame,Int.sub_add_cancel]

theorem world.after (z : Int) (n : Nat) :
    run (world z) (512*n)=world (z+n) := by
  funext j
  rw [world.at,page.after,world,show j-512*z-↑(512*n:Nat)=j-512*(z+n) by omega]

theorem world.natural (n : Nat) : world n=run base (512*n) := by
  rw [← world.zero,world.after,Int.zero_add]

end Rule30.Rotor.Front.Pair.Compass.Four.Signed
