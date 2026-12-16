import Rule30.CompassQueueFlareForkBranch
import Rule30.CompassQueueFlareForkCheck

/-! The moving parser sees a productive branch and a complete
alternative terminating branch. The stationary observer reads the
two generated highs at one fixed site interval on either history. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Fork
open Fast (Top)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
open Binary (parse)
set_option Elab.async false
set_option maxRecDepth 6000

theorem alarmAt (b p q : Bool) (t : Nat) :
    alarm.fires (history b p q t) ↔
      b=true ∧ ((p=false ∧ t=444) ∨ (p=q ∧ t=2627)) := by
  rw [fixed b p q (verified b p q) t,expect]
  simp

theorem positive (p q : Bool) :
    let y := history true p q
    y 136 202=(!p) ∧ y 664 726=(p==q) ∧ y 2872 2930=y 664 726 := by
  have h := pins true p q (verified true p q)
  cases p <;> cases q <;> exact ⟨h.1,h.2.1,h.2.2.trans h.2.1.symm⟩

theorem markers (p q : Bool) :
    let y := history true p q
    ∀ t, alarm.fires (y t) ↔
      (y 136 202=true ∧ t=444) ∨ (y 664 726=true ∧ t=2627) := by
  intro y t
  dsimp only [y]
  rw [alarmAt,(positive p q).1,(positive p q).2.1]
  simp

theorem unedited (b : Bool) (t : Nat) :
    alarm.fires (run (board b) t) ↔ b=true ∧ (t=444 ∨ t=2627) := by
  rw [←original b,alarmAt]
  simp

theorem genuine (b : Bool) : alarm.eventually (code.row [b]) ↔ b=true := by
  rw [placed]
  constructor
  · rintro ⟨t,h⟩
    exact ((unedited b t).mp h).1
  exact fun e => ⟨444,(unedited b _).mpr ⟨e,.inl rfl⟩⟩

theorem forged (p q : Bool) (t : Nat) : ¬alarm.fires (history false p q t) :=
  fun h => Bool.false_ne_true ((alarmAt _ _ _ _).mp h).1

theorem sameCut (t : Nat) (i : Int) :
    history true true false (136+8*t) (i+136+↑(8*t:Nat))=other t i := by
  rw [onwards,raised]
  rfl

theorem generated :
    let c := clock true
    parse c 2 (c.row 17) 1 [true,false]=true ∧
    parse c 2 (c.row 83) 2 [false,true,false]=true ∧
    parse c 2 (c.row 95) 3 [true,false]=true ∧
    parse c 2 (c.row 359) 4 [false,true,false]=true ∧
    run c.x 136 202=true ∧ run c.x 136 200=false ∧
    run c.x 136 198=false ∧ run c.x 136 197=true ∧
    run c.x 664 728=false ∧ run c.x 664 726=true ∧ run c.x 664 725=false ∧
    run c.x 760 822=true ∧ run c.x 2872 2930=true := by
  refine ⟨(mounted.moves 1).2.1,(mounted.moves 2).2.1,(mounted.moves 3).2.1,
    (mounted.moves 4).2.1,?_⟩
  have h (i t : Nat) : run (clock true).x t (42+↑i+↑t)=(Ray.walk seed t).testBit i :=
    mounted.upper.run t i
  have k := (positive false false).2.2
  rw [original] at k
  have h1 : run (clock true).x 136 202=true := (h 24 136).trans (by decide +kernel)
  have h2 : run (clock true).x 664 726=true := (h 20 664).trans (by decide +kernel)
  exact ⟨h1,(h 22 136).trans (by decide +kernel),(h 20 136).trans (by decide +kernel),
    (h 19 136).trans (by decide +kernel),(h 22 664).trans (by decide +kernel),h2,
    (h 19 664).trans (by decide +kernel),(h 20 760).trans (by decide +kernel),k.trans h2⟩

theorem veto :
    let y := history true true false
    y 136 202=false ∧ y 136 200=false ∧
    y 664 728=false ∧ y 664 726=false ∧ y 664 725=false ∧
    y 2872 2930=false ∧ ∀ t, ¬alarm.fires (y t) := by
  have h (i t : Nat) (l : 0<i) :
      history true true false (136+8*t) (42+↑i+136+↑(8*t:Nat))=
      (Ray.walk seed (8*(13+t))).testBit i := by
    rw [sameCut,(intact t).1.2 (42+↑i) (by omega)]
    exact mounted.upper.run (8*(13+t)) i
  have v := positive true false
  refine ⟨v.1,(h 22 0 (by decide)).trans (by decide +kernel),(h 22 66 (by decide)).trans (by decide +kernel),
    v.2.1,(h 19 66 (by decide)).trans (by decide +kernel),v.2.2.trans v.2.1,?_⟩
  intro t
  rw [alarmAt]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Fork
