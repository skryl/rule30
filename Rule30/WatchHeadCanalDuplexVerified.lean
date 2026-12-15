import Rule30.WatchHeadCanalDuplexCohort

/-! The common oscillator receives the genuine marked head followed
by a variable number of physical equality checks. Its break agrees
exactly with the untimed spatial alarm and raw Queue report. -/
namespace Rule30.SparseTag.Tide.Duplex.Challenge
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)
open Focus.Path (state)
open Column.Heartbeat (pulse lost breaks)
open Cable.Dual.Guard (Silent)
set_option maxRecDepth 4500

variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool) (a : size xs.length n≤B)
include a

theorem works :
    let w := raw xs n b
    let x := (code B).row w
    let q := clock B xs n b
    let t := time xs n
    let k := index xs.length n
    x=q.x ∧ (Beat.simulation Prefix.alarm).Rel (CTS.initial program w) x ∧
    q.Loaded program ∧
    ((∃i,lost x i) ↔ Reaches (CTS.initial program w)) ∧
    ((∃i,lost x i) ↔ Prefix.alarm.eventually x) ∧
    ((∃i,lost x i) ↔ ∃i,q.RawReport (shape program) 3 i 0) ∧
    ((∃i,lost x i) ↔ q.Mark program.size 3 (q.row (age xs n))) ∧
    q.tap (3*k+1)=ray B ∧ q.tap (3*k+1)+↑t=point B xs n ∧
    (∀v,breaks x v ↔ v=missTime B ∧ b=true) := by
  have e := (encoded B xs n b a).trans (actual B xs n b).symm
  have l := loss B xs n b a
  have r := result B xs n b a
  refine ⟨e,initialized B xs n b a,loaded B xs n b,?_,?_,?_,?_,selected B xs n b,location B xs n b a,?_⟩
  · rw [encoded B xs n b a,l,source]
  · rw [encoded B xs n b a,l,r]
  · rw [encoded B xs n b a,l,←r,←actual B xs n b]
    exact observer B xs n b a
  · rw [encoded B xs n b a,l]
    exact (qualified B xs n b).symm
  intro v
  rw [encoded B xs n b a,exactBreak B xs n b a]

theorem veto :
    let q := clock B xs n true
    let i := index xs.length n
    let t := time xs n
    q.RawReport (shape program) 3 i 0 ∧
    (∀j<i,¬q.RawReport (shape program) 3 j 0) ∧
    q.Mark program.size 3 (q.row (age xs n)) ∧
    ¬q.Mark program.size 3 (Fork.viewed q (3*i+1) t 0) ∧
    breaks q.x (missTime B) ∧
    Silent (Fork.cut q (3*i+1) t) t ∧
    2<count B xs n ∧
    ∀v<count B xs n,∀j : Bool,Silent (edited B xs n true v j) (t+9*v) := by
  have f := generatedFirst B xs n
  have g := (positive B xs n a).2.2.2.1
  rw [←actual B xs n true] at g
  have l := plenty B xs n a
  have r : 2<count B xs n := by unfold size Ratio.size at a;omega
  exact ⟨f.1,f.2.1,f.2.2.2,erased B xs n,g,(intervention B xs n true a).2.2 (.inl rfl),r,
    essential B xs n a⟩

theorem continuing :
    let q := clock B xs n false
    (∀i,¬q.RawReport (shape program) 3 i 0) ∧
    (∀i,∃j≥i,writes (state program (raw xs n false) j)) ∧
    (∀t,run q.x t 2=pulse t) ∧ ¬Prefix.alarm.eventually q.x := by
  refine ⟨fun i l => (sustained xs n i).2 ((reports B xs n false i).mp l),
    recurring xs n,?_⟩
  rw [actual]
  exact ⟨(allTime B xs n a).2.1,fun f => Bool.false_ne_true ((result B xs n false a).mp f)⟩

omit a in
theorem unbounded :
    (∃t,lost (automatic.row (raw xs n b)) t) ↔ Reaches (CTS.initial program (raw xs n b)) := by
  rw [installed,length,encoded _ _ _ _ (Nat.le_refl _),loss _ _ _ _ (Nat.le_refl _),source]

omit a in
theorem inseparable {L : Bits → Prop} (d : Nat) (hd : 0<d)
    (h : ∀n,d∣n+1 → ∀b,L (raw xs n b) ↔ (∃t,lost (automatic.row (raw xs n b)) t)) :
    ¬regular L := by
  apply nonregular xs d hd
  intro n l b
  rw [h n l b,unbounded,source]

end Rule30.SparseTag.Tide.Duplex.Challenge
