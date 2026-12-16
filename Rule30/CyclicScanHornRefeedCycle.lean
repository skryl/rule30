import Rule30.CyclicScanHornRefeedHead

/-! The second generated bit appears at the actual source head. If occupied, the machine cycles forever through 0100 and 1000 with the same bit on seven. Otherwise the fixed vertical and spatial alarms report every empty visit. -/
namespace Rule30.CyclicScan.Horn.Refeed
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
set_option Elab.async false

open Symbol

variable {x : Row} {p q : Nat} {a : Bool}

theorem retained (g : Ready x p q a true) (u v : Bool) (k : Nat) :
    let z := path x p q u v (tick (late p q+k))
    z 7=v ∧ z 0=(v && odd k) ∧ z 3=(v && !odd k) := by
  have d := interval p q
  have t := dates p q
  have b : boundary p q true=late p q := rfl
  have h := branch g u v (late p q+k)
  rw [choice,if_neg (by omega),if_neg (by omega),label,if_neg (by omega),if_neg (by omega),
    if_neg (by omega),tail,b,if_neg (by omega),Nat.add_sub_cancel_left] at h
  let z := path x p q u v (tick (late p q+k))
  have l : 8≤width (final v (odd k)) := (by decide : ∀i,8≤width i) _
  have e : z 7=(data (final v (odd k))).testBit 7 := (h.word 7 (by omega)).symm
  have f : z 0=(data (final v (odd k))).testBit 0 := (h.word 0 (by omega)).symm
  have m : z 3=(data (final v (odd k))).testBit 3 := (h.word 3 (by omega)).symm
  change z 7=v ∧ z 0=(v && odd k) ∧ z 3=(v && !odd k)
  rw [e,f,m]
  generalize odd k=c
  cases v <;> cases c <;> decide

theorem reentry (g : Ready x p q a true) (u v : Bool) :
    let z := path x p q u v (tick (late p q))
    let y := twoEdits x p q u v
    rawHead z p q (late p q)=emitted y ∧ z 3=y 7 ∧
    (if path x p q u v (tick (late p q)+1438) sensor then rawHead z p q (late p q) else [])=
      payload y := by
  have d := interval p q
  have b : boundary p q true=late p q := rfl
  have e : line p q v true (late p q)=spin v 0 := by
    rw [←b];exact after _ _ _ _ 0
  have m := occupied g u v (late p q)
  rw [choice,if_neg (by omega),if_neg (by omega),e] at m
  have f := (retained g u v 0).2.2
  rw [Nat.add_zero] at f
  have h := secondReady g u v
  dsimp only
  rw [word g,choice,if_neg (by omega),if_neg (by omega),e,
    h.words.2.2,h.words.2.1,h.read.1,f]
  cases v
  · rw [if_neg (fun w => m.mp w rfl)]
    decide
  rw [if_pos (m.mpr (by decide))]
  decide

theorem verdict (g : Ready x p q a true) (u v : Bool) (t : Nat) :
    let a := ∃j,late p q≤j ∧ t=tick j+952 ∧ v=false
    (vertical x p q u v t ↔ a) ∧ (detector.fires (path x p q u v t) ↔ a) := by
  dsimp only
  rw [(alarm g u v t).1,(alarm g u v t).2,and_self]
  simp only [signal,ended,show boundary p q true=late p q by rfl]
  apply exists_congr
  intro j
  exact ⟨fun k => ⟨k.2.2,k.1,k.2.1⟩,fun k => ⟨k.2.1,k.2.2,k.1⟩⟩

end Rule30.CyclicScan.Horn.Refeed
