import Rule30.WatchHeadCanalDuplexRaw

/-! On the nonregular Tide promise the loss of a single oscillator
high agrees with the genuine marked head, its raw report and the
stationary spatial alarm. Both tests are untimed. -/
namespace Rule30.SparseTag.Tide.Duplex
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal (Fork.cut)
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)
open Focus.Path (state)
open Column.Heartbeat (pulse lost breaks)
open Cable.Oscillator (pin)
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
    q.tap (3*k+1)=ray B ∧ q.tap (3*k+1)+↑t=point B xs n ∧
    (run x t (point B xs n)=true ↔ q.Mark program.size 3 (q.row (age xs n))) ∧
    (∀u,breaks x u ↔ u=missTime B ∧ run x t (point B xs n)=true) := by
  have e := (encoded B xs n b a).trans (actual B xs n b).symm
  have l := loss B xs n b a
  have r := result B xs n b a
  refine ⟨e,initialized B xs n b a,loaded B xs n b,?_,?_,?_,selected B xs n b,location B xs n b a,?_,?_⟩
  · rw [encoded B xs n b a,l,source]
  · rw [encoded B xs n b a,l,r]
  · rw [encoded B xs n b a,l,←r,←actual B xs n b]
    exact observer B xs n b a
  · rw [encoded B xs n b a,read B xs n b a]
    exact (qualified B xs n b).symm
  intro u
  rw [encoded B xs n b a,read B xs n b a,exactBreak B xs n b a]

theorem shared (ys : Bits) (m : Nat) (c : Bool) (e : size ys.length m≤B)
    (t : Nat) (i : Int) (l : t≤tempo B) (h : i<142+72*↑(tempo B)+32*↑t) :
    run ((code B).row (raw xs n b)) t i=run ((code B).row (raw ys m c)) t i := by
  rw [encoded B xs n b a,encoded B ys m c e]
  exact west B xs n b ys m c t i l h

theorem spread {ys : Bits} {m : Nat} (e : size ys.length m≤B)
    (l : size xs.length n=size ys.length m)
    (h : xs≠ys ∨ n≠m) :
    (clock B xs n b).tap (address xs.length n+1)=(clock B ys m b).tap (address ys.length m+1) ∧
    time xs n≠time ys m ∧ count B xs n≠count B ys m := by
  have z : time xs n≠time ys m := by
    intro u
    obtain ⟨r,s⟩ := distinct xs n l u
    simp [r,s] at h
  rw [selected,selected]
  refine ⟨rfl,z,?_⟩
  have h₁ := fits B xs n xs xs
  have h₂ := fits B ys m ys ys
  rw [tests,Cable.Duplex.length] at h₁ h₂
  rw [←moment B xs n a,←moment B ys m e] at z
  omega

theorem veto :
    let q := clock B xs n true
    let i := index xs.length n
    let t := time xs n
    let y := Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork.cut q (3*i+1) t
    q.RawReport (shape program) 3 i 0 ∧
    (∀j<i,¬q.RawReport (shape program) 3 j 0) ∧
    q.Mark program.size 3 (q.row (age xs n)) ∧
    ¬q.Mark program.size 3
      (Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork.viewed q (3*i+1) t 0) ∧
    breaks q.x (missTime B) ∧
    (∀j,run y j 2=pulse (t+j)) ∧ ¬Prefix.alarm.eventually y := by
  have f := first B xs n
  have g := (positive B xs n a).2.2.2.1
  rw [←actual B xs n true] at g
  exact ⟨f.1,f.2.1,f.2.2.2,erased B xs n,g,healed B xs n a,
    fun v => Bool.false_ne_true ((intervention B xs n true a).1.mp v).symm⟩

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

end Rule30.SparseTag.Tide.Duplex
