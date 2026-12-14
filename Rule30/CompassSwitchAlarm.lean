import Rule30.CompassSwitchPages

/-!
Before the first zero the detector is silent. The finite overlap
with the moving program is checked by a forward sweep from a
certified earlier word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Switch
open Ruler
open Four (sweep)

private def prior (u : Bool) := if u then 0x39bad36ade03 else 0x39bad30357f1

private def start (u : Bool) : Row := fun j => (prior u).testBit (j+17).toNat

private theorem old (u : Bool) : Strip (start u) (-17) (prior u) := by
  intro i
  rw [start,show ((-17:Int)+i+17).toNat=i by omega]

private theorem blank (u : Bool) (i : Nat) (lo : 46≤i) : (prior u).testBit i=false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show prior u<2^46 by cases u <;> decide)
    (Nat.pow_le_pow_right (by decide) lo))

set_option maxRecDepth 4000 in
private theorem present (u : Bool) : Strip (seed u) (-17) (sweep 1 (prior u) 64) := by
  intro i
  by_cases h : i<46
  · exact (show ∀ b : Bool, ∀ j : Fin 46,
      seed b (-17+j.val)=(sweep 1 (prior b) 64).testBit j.val
      by decide +kernel) u ⟨i,h⟩
  rw [← page.zero u,page.clear _ _ _ (by omega)]
  symm
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show sweep 1 (prior u) 64<2^46 by cases u <;> decide +kernel)
    (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem previous (u : Bool) : Strip (page u (-1)) (-17) (prior u) := by
  have e : Four.Signed.East (start u) := fun j h => blank _ _ (by omega)
  have a : ∀ j≥ -17, page u (-1) j=start u j := by
    apply reverse (page.east _ _) e 64
    rw [page.succ,show (-1:Int)+1=0 by decide,page.zero]
    intro j hj
    obtain ⟨i,rfl⟩ : ∃ i : Nat, j= -17+↑i := ⟨(j+17).toNat,by omega⟩
    exact (present u i).trans ((old u).after 64 i).symm
  intro i
  rw [a _ (by omega),old]

set_option maxRecDepth 3000 in
private theorem avoid : ∀ u : Bool, ∀ d : Fin 45, ¬∀ i : Fin 18,
    (sweep 1 (prior u) (63-d.val)).testBit (i.val+d.val+1)=(0x2ab0e:Nat).testBit i.val :=
  by decide +kernel

private theorem near (u : Bool) {k : Nat} (lo : 19≤k) (hi : k<64) :
    ¬alarm.fires (run (world u (-1)) k) := by
  intro h
  let d : Fin 45 := ⟨63-k,by omega⟩
  apply avoid u d
  intro i
  have a := (alarm.iff _).mp h i.val i.isLt
  rw [world.at,show (-17:Int)+i.val-64*(-1)-k= -17+↑(i.val+d.val+1:Nat)
    by dsimp only [d];omega,(previous u).after k] at a
  rw [show 63-d.val=k by dsimp only [d];omega]
  exact a

private theorem empty (u : Bool) (z : Int) (t : Nat) :
    ∀ j≥29, frame (page u z) t j=false := by
  induction t with
  | zero => rw [origin];exact page.clear _ _
  | succ t ih =>
    intro j h
    rw [add,Rotor.tick,ih j h,ih _ (by omega),ih _ (by omega)]
    rfl

theorem alarm.before (u : Bool) (z : Int) (t : Nat) (h : 64*z+t<0) :
    ¬alarm.fires (run (world u z) t) := by
  by_cases f : 64*z+t≤ -46
  · intro g
    have q := (alarm.iff _).mp g 1 (by decide)
    rw [world.at,empty _ _ _ _ (by omega)] at q
    contradiction
  let n := (-1-z).toNat
  have a : z+n= -1 := by unfold n;omega
  rw [show t=64*n+(t-64*n) by omega,run_add,world.after,a]
  exact near u (by omega) (by omega)

theorem alarm.exact (u : Bool) (z : Int) (t : Nat) :
    alarm.fires (run (world u z) t) ↔ 64*z+t=0 ∨ 64*z+t=128 := by
  by_cases pos : 0≤z
  · obtain ⟨n,rfl⟩ : ∃ n : Nat, z=n := ⟨z.toNat,by omega⟩
    rw [world.pos,← run_add,event]
    omega
  by_cases neg : 64*z+t<0
  · exact ⟨fun p => False.elim (alarm.before u z t neg p),by omega⟩
  let n := (-z).toNat
  have a : z+n=0 := by unfold n;omega
  rw [show t=64*n+(t-64*n) by omega,run_add,world.after,a,world.zero,event]
  omega

theorem alarm.reaches (u : Bool) (z : Int) :
    alarm.eventually (world u z) ↔ z≤2 := by
  constructor
  · rintro ⟨t,h⟩
    have q := (alarm.exact _ _ _).mp h
    omega
  intro h
  exact ⟨(128-64*z).toNat,(alarm.exact _ _ _).mpr (by omega)⟩

end Rule30.Rotor.Front.Pair.Compass.Switch
