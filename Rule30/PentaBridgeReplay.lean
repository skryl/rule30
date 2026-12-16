import Rule30.PentaBridgeWall

/-! One orbit supplies the earlier adaptive observations, the mask,
and the selected generated singleton. The initialized length is given. -/
namespace Rule30.Penta.Bridge
open Rotor.Front.Pair.Compass
open Queue.Flare
set_option Elab.async false

def panel (b : Bool) := Beam.east (row b) (-231091)

theorem retained (b : Bool) : Veil.Past.Retains q (raw b) (panel b) 2 := by
  intro j l u
  have g : -27≤q.tap (Veil.rank j) := by
    have v : q.tap (Veil.rank 2)= -27 := taps 2
    rcases Nat.eq_or_lt_of_le l with rfl|a
    · rw [v];exact Int.le_refl _
    exact v ▸ Int.le_of_lt (q.decreasing (show Veil.rank j<Veil.rank 2 by
      unfold Veil.rank;omega))
  let z := q.tap (Veil.rank j)+↑(q.P*u)
  change run (panel b) (q.P*u) z=run (raw b) (q.P*u) z
  rw [panel,Beam.translate,Int.sub_neg]
  exact stream b _ _ (by unfold z;omega)

theorem replay (b : Bool) (i : Fin 3) :
    let t := Veil.opening program q (panel b) 2 i.val
    t=calendar b i.val ∧
    Veil.head q (panel b) t=(tape b i.val).head?.getD false :=
  ⟨(Veil.Past.openings (loaded b) (born b).1 (retained b) (Nat.le_of_lt_succ i.isLt)).trans
    (date b i),Veil.Past.liveRead (loaded b) (born b).1 (retained b)
    (Nat.le_of_lt_succ i.isLt)⟩

theorem issue (b : Bool) :
    let t := Veil.opening program q (panel b) 2 b.toNat
    Veil.write program q (panel b) t=[b] ∧ Veil.origin t=2 ∧ Veil.width t=2 := by
  dsimp only
  let i : Fin 3 := ⟨b.toNat,by cases b <;> decide⟩
  have h := replay b i
  change Veil.write program q (panel b) (Veil.opening program q (panel b) 2 i.val)=[b] ∧ _
  rw [Veil.write,h.2,h.1,cursor]
  constructor
  · cases b <;> rfl
  rw [←date]
  have v := Veil.layout program q (input b) (loaded b) i.val
    (Veil.earlier_live program _ _ (active b i))
  exact ⟨v.2.2.1,v.2.1.trans (by cases b <;> rfl)⟩

theorem heads (b : Bool) (i : Fin 3) :
    run (row b) (epoch b i.val) (site b i.val+231091)=(tape b i.val).head?.getD false := by
  rw [stream]
  · exact sample b i
  have : dist i.val≤27 := (show ∀j : Fin 3,dist j.val≤27 by decide) i
  unfold site;omega

theorem mask (b : Bool) :
    Veil.keyAt q (panel b) 2 2 1 0=(!b) ∧ run (row b) 1752 232816=(!b) := by
  have g : Veil.keyAt q (panel b) 2 2 1 0=(!b) :=
    ((retained b).key 2 2 1 0 (by decide)).trans
      ((Veil.measured q 2 (phase b) 2 1 0 (by decide) (by decide)).trans (masks b 2))
  refine ⟨g,?_⟩
  have a : q.tap (Veil.rank (2+0))= -27 := taps 2
  rw [Veil.key_literal,a,stepSize,show 8*Veil.due 2 2 1=1752 by decide +kernel,
    panel,Beam.translate,show (-27:Int)+↑(1752:Nat)- -231091=232816 by decide] at g
  exact g

theorem generated (b : Bool) : run (row b) 2776 233840=b := by
  have h := stream b 2776 2749 (by decide)
  rw [show (2749:Int)+231091=233840 by decide,same] at h
  exact h

end Rule30.Penta.Bridge
