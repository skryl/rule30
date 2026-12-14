import Rule30.CompassDuplexPages

/-!
The same eleven physical sites detect zero in either direction,
through every ordinary tick, including ticks inside the operation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duplex
open Ruler

private theorem outside (b e : Bool) {z : Int} {t : Nat} {j : Int}
    (g : 8<j-310*z-t) : run (world b e z) t j=sky (t%10) j := by
  rw [world.at,((page.east b e z).after t) _ g,Nat.zero_add,rail,Int.sub_add_cancel,
    sky,sky,show (31-(j-310*z))%155=(31-j)%155 by omega]
  simp only [Quick.Decade.ground,Quick.Decade.field,show (t%10+6)%10=(t+6)%10 by omega]

private theorem remote (b e : Bool) {z : Int} {t : Nat} (far : 310*z+t≤ -16) :
    ¬alarm.fires (run (world b e z) t) := by
  have s : ∀ p : Fin 10, ¬∀ i : Fin 11, sky p.val (-7+i.val)=(171:Nat).testBit i.val :=
    by decide +kernel
  intro h
  apply s ⟨t%10,by omega⟩
  intro i
  have q := (alarm.iff _).mp h i.val i.isLt
  rw [outside b e (by omega)] at q
  exact q

private def witness : Nat → Nat
  | 1 | 3 => 0
  | 4 | 10 => 8
  | 8 => 9
  | 11 => 5
  | 15 => 1
  | _ => 10

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem nearby : ∀ b e : Bool, ∀ n : Fin 15,
    let i := witness (n.val+1)
    earlier (seed b e) (n.val+1) (-7+i+↑(n.val+1:Nat))≠(171:Nat).testBit i := by
  decide +kernel

theorem alarm.before (b e : Bool) {z : Int} {t : Nat} (h : 310*z+t<0) :
    ¬alarm.fires (run (world b e z) t) := by
  by_cases f : 310*z+t≤ -16
  · exact remote b e f
  let n : Fin 15 := ⟨(-310*z-t-1).toNat,by omega⟩
  have hn : (n.val:Int)+1= -310*z-t := by dsimp [n];omega
  let i := witness (n.val+1)
  have lo : i<11 := (show ∀ q : Fin 15, witness (q.val+1)<11 by decide) n
  intro u
  have q := (alarm.iff _).mp u i lo
  obtain ⟨m,rfl⟩ : ∃ m : Nat, z= -↑m := ⟨(-z).toNat,by omega⟩
  rw [world.at,page.neg,show 310*m=t+(n.val+1) by omega,
    earlier.after (seed.armed b e).east,
    show (-7:Int)+i-310*(-↑m)-t= -7+i+↑(n.val+1:Nat) by omega] at q
  exact nearby b e n q

theorem alarm.exact (b e : Bool) (z : Int) (t : Nat) :
    alarm.fires (run (world b e z) t) ↔ 310*z+t=0 := by
  by_cases pos : 0≤z
  · obtain ⟨n,rfl⟩ : ∃ n : Nat, z=n := ⟨z.toNat,by omega⟩
    rw [world.pos,← run_add,alarm.event]
    omega
  by_cases neg : 310*z+t<0
  · exact ⟨fun p => False.elim (alarm.before b e neg p),by omega⟩
  let n := (-z).toNat
  have a : z+n=0 := by unfold n;omega
  rw [show t=310*n+(t-310*n) by omega,run_add,world.after,a,world.zero,alarm.event]
  omega

theorem alarm.reaches (b e : Bool) (z : Int) :
    alarm.eventually (world b e z) ↔ z≤0 := by
  constructor
  · rintro ⟨t,h⟩
    have a := (alarm.exact _ _ _ _).mp h
    omega
  intro h
  exact ⟨(-310*z).toNat,(alarm.exact _ _ _ _).mpr (by omega)⟩

end Rule30.Rotor.Front.Pair.Compass.Duplex
