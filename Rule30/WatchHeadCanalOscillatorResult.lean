import Rule30.WatchHeadCanalOscillatorVeto

/-! On the nonregular Tide promise the loss of a single oscillator
high agrees with the genuine marked head, its raw report and the
stationary spatial alarm. Both tests are untimed. -/
namespace Rule30.SparseTag.Tide.Beat
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal (Fork.cut)
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)
open Focus.Path (state)
open Column.Heartbeat (pulse lost breaks)
open Cable.Oscillator (pin)
set_option maxRecDepth 4500

def stack (L : Nat → Nat) (f : Nat → Bits → Row) : Encoding where
  left := Rounds.left
  right := ⟨[false],by decide⟩
  start _ := site 0
  data w := (encode (L w.length) (f w.length)).data w

private theorem embedded (L : Nat → Nat) (f : Nat → Bits → Row) (w : Bits) :
    (stack L f).row w=(encode (L w.length) (f w.length)).row w := rfl

def automatic := stack width input

theorem installed (w : Bits) : automatic.row w=(code w.length).row w := embedded width input w

variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool) (a : size xs.length n≤B)
include a

theorem works :
    let w := raw xs n b
    let x := (code B).row w
    let q := clock B xs n b a
    let t := time xs n
    let k := index xs.length n
    x=q.x ∧ (simulation Prefix.alarm).Rel (CTS.initial program w) x ∧
    q.Loaded program ∧
    ((∃i,lost x i) ↔ Reaches (CTS.initial program w)) ∧
    ((∃i,lost x i) ↔ Prefix.alarm.eventually x) ∧
    ((∃i,lost x i) ↔ ∃i,q.RawReport (shape program) 3 i 0) ∧
    q.tap (3*k+1)+↑t=port B xs n ∧
    (run x t (port B xs n)=true ↔ q.Mark program.size 3 (q.row (age xs n))) ∧
    (∀u,breaks x u ↔ u=missTime B ∧ run x t (port B xs n)=true) := by
  have e := (encoded B xs n b a).trans (actual B xs n b a).symm
  have l := loss B xs n b a
  have r := result B xs n b a
  refine ⟨e,initialized B xs n b a,loaded B xs n b a,?_,?_,?_,location B xs n b a,?_,?_⟩
  · rw [encoded B xs n b a,l,source]
  · rw [encoded B xs n b a,l,r]
  · rw [encoded B xs n b a,l,←r,←actual B xs n b a]
    exact observer B xs n b a
  · rw [encoded B xs n b a,headValue B xs n b a]
    exact (qualified B xs n b a).symm
  intro u
  rw [encoded B xs n b a,headValue B xs n b a,exactBreak B xs n b a]

theorem shared (ys : Bits) (m : Nat) (c : Bool) (e : size ys.length m≤B)
    (t : Nat) (i : Int) (l : t<tempo B) (h : i≤pin (tempo B)) :
    run ((code B).row (raw xs n b)) t i=run ((code B).row (raw ys m c)) t i := by
  rw [encoded B xs n b a,encoded B ys m c e,unchanged B xs n b a t l i h,
    unchanged B ys m c e t l i h]

theorem veto :
    let q := clock B xs n true a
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
  have f := first B xs n a
  have g := (positive B xs n a).2.2.2.1
  rw [←actual B xs n true a] at g
  exact ⟨f.1,f.2.1,f.2.2.2,erased B xs n a,g,forever B xs n a,
    fun v => Bool.false_ne_true ((intervention B xs n true a).1.mp v).symm⟩

theorem continuing :
    let q := clock B xs n false a
    (∀i,¬q.RawReport (shape program) 3 i 0) ∧
    (∀i,∃j≥i,writes (state program (raw xs n false) j)) ∧
    (∀t,run q.x t 2=pulse t) ∧ ¬Prefix.alarm.eventually q.x := by
  refine ⟨fun i l => (sustained xs n i).2 ((reports B xs n false a i).mp l),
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

end Rule30.SparseTag.Tide.Beat
