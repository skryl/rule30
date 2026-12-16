import Rule30.TagRelayApexBeaconReverse

/-! A common sensor prefix for every installed receiver. The proof covers the 662 startup ticks by recovering the initial light cone. The corridor supplies all samples through the last accessible stock site. -/
namespace Rule30.TagRelay.Apex.Beacon
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Fixed (tone baseline)
open Fir (view)
set_option Elab.async false

variable {x y z : Row} {r : Receiver} {n t : Nat} {i : Nibble}

theorem overlap (g : Ready x (route r n y) i) (h : Ready z Fixed.lower i) (l : 148≤n)
    (j : Int) (a : -1523≤j) (b : j< -5) : run x 22 j=run z 22 j := by
  apply rewind (t:=640) (a:=-1523) (b:=-1285) _ _ _ a (by omega)
  · intro u p q
    rw [installedBlank g _ p (by omega),fixedBlank h _ p (by omega)]
  intro u p q
  have v := (routed g l).2.1 (u+1285) (by change -1736-9*(n:Int)-2≤_;omega) (by omega)
  have w := (Fixed.transmit h).1 (u+1285) (by omega)
  rw [←run_add,←run_add]
  have k := v.trans w.symm
  rwa [start,start,view,view,show (-645:Int)+(u+1285)=u+↑(640:Nat) by omega] at k

private theorem suffix : ∀k : Fin 27,key.testBit k.val=Fixed.lower (↑k.val-27) :=
  by decide +kernel

theorem identical (g : Ready x (route r n y) i) (h : Ready z Fixed.lower i) (l : 148≤n)
    (j : Int) (a : -1545≤j) (b : j<17) : x j=z j := by
  apply rewind (t:=22) (a:=-1545) (b:=-27) _ _ _ a (by omega)
  · intro u p q
    by_cases e : u<0
    · rw [g.base _ e,h.base _ e,route,load,feed,if_neg (by omega)]
      have s := suffix ⟨(u+27).toNat,by omega⟩
      dsimp only at s
      rwa [show (↑(u+27).toNat:Int)-27=u by omega] at s
    have d : 27≤span i := (by decide : ∀v,27≤span v) _
    have s := (g.word u.toNat (by omega)).symm.trans (h.word u.toNat (by omega))
    rwa [show (0:Int)+↑u.toNat=u by omega] at s
  intro u p q
  exact overlap g h l _ (by omega) (by omega)

theorem hears (g : Ready x (route r n y) i) (l : 148≤n) (h : t≤2161+9*n) :
    run x t sensor=tone i t := by
  by_cases s : t<662
  · rw [←Fixed.trace (Fixed.ready i)]
    apply light_cone
    intro j a b
    exact identical g (Fixed.ready _) l _ (by unfold sensor at *;omega) (by unfold sensor at *;omega)
  have v := (routed g l).hears (t:=t-662) (j:=-239)
    (by change -1736-9*(n:Int)-2≤_;omega) (by decide)
  have w := (Fixed.ready i)
  have d := (Fixed.transmit w).hears (t-662)
  rw [start,Fir.view_run,view,←run_add,show 662+(t-662)=t by omega] at v d
  rw [←Fixed.trace w]
  change run x t (-645+ -239)=run (Fixed.install i) t (-645+ -239)
  rw [v,d,beat]
  simp

end Rule30.TagRelay.Apex.Beacon
