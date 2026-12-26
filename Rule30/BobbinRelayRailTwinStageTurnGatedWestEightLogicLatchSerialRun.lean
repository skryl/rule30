import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchSerialAdd

/-!
The register trajectory is derived from the disjunctions by the
physical feedback law. The dates include the initial load pair. The
last result reaches another gate at tick 704 on the same orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Serial
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 1800000

theorem first (u v f : Bool) : (!(u && v) && ((u || v) && f))=pair u v f := by
  cases u <;> cases v <;> cases f <;> rfl

theorem second (u v f : Bool) : (!pair u v f && !(u && v))= !carry u v f := by
  cases u <;> cases v <;> cases f <;> rfl

theorem plus (u v f : Bool) : (low u v f).toNat+2*(carry u v f).toNat=
    u.toNat+v.toNat+f.toNat := by
  cases u <;> cases v <;> cases f <;> decide

namespace Add
variable (u v f : Bool) (z : Nat)

theorem trajectory :
    let w := word u v f z
    mark w 0=(u && v) ∧ mark w 1=pair u v f ∧ mark w 2= !carry u v f ∧
    mark w 3=carry u v f ∧ mark w 4=zero u v f ∧ mark w 5=low u v f := by
  obtain ⟨a,b,c,d,e⟩ := inputs u v f z
  have h := start u v f z
  have i : mark (word u v f z) 0=(u && v) := entryProduct h
  have j := next h 0
  rw [i,a,first] at j
  have k := next h 1
  rw [j,b,second] at k
  have l := next h 2
  rw [k,c,Bool.not_not,Bool.and_self] at l
  have m := next h 3
  rw [l,d,show (!carry u v f && zero u v f)=zero u v f by
    cases u <;> cases v <;> cases f <;> rfl] at m
  have n := next h 4
  rw [m,e,show (!zero u v f && low u v f)=low u v f by
    cases u <;> cases v <;> cases f <;> rfl] at n
  exact ⟨i,j,k,l,m,n⟩

theorem physical :
    let r := pre (word u v f z)
    Rule30.run r 16 1=(u && v) ∧ Rule30.run r 144 (-15)=pair u v f ∧
    Rule30.run r 272 (-31)= !carry u v f ∧ Rule30.run r 400 (-47)=carry u v f ∧
    Rule30.run r 528 (-63)=zero u v f ∧ Rule30.run r 656 (-79)=low u v f :=
  trajectory u v f z

theorem fullAdder :
    let r := pre (word u v f z)
    (Rule30.run r 656 (-79)).toNat+2*(Rule30.run r 400 (-47)).toNat=
      u.toNat+v.toNat+f.toNat := by
  obtain ⟨_,_,_,a,_,b⟩ := physical u v f z
  dsimp only
  rw [a,b]
  exact plus u v f

theorem useBoth :
    let r := pre (word u v f z)
    Rule30.run r 336 (-37)=carry u v f ∧ Rule30.run r 448 (-56)=carry u v f ∧
    Rule30.run r 592 (-69)=low u v f ∧ Rule30.run r 704 (-88)=low u v f := by
  obtain ⟨_,_,_,a,_,b⟩ := trajectory u v f z
  have h := start u v f z
  have i := (update h 2).2.2.symm.trans a
  have j := (update h 3).1.trans a
  have k := (update h 4).2.2.symm.trans b
  have l := (update h 5).1.trans b
  dsimp only [ports] at j l
  exact ⟨i,j,k,l⟩

end Add
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Serial
