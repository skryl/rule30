import Rule30.WatchHeadCanalDuplexCompanion

/-! On one live family the raw tap is high at the selected date
without even a nonempty parse. A genuine later pair clears it.
Either local repair at that pair alone now breaks the oscillator. -/
namespace Rule30.SparseTag.Tide.Duplex.Challenge
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost pulse)
open Cable.Duplex (Response station ticks change valid act Pair Program)
open Cable.Dual.Guard (Silent)
set_option maxRecDepth 4500

variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool) (a : size xs.length n≤B)
include a

theorem verdict :
    let i := delay xs n
    let m := cell B xs n i
    let z := atTrial B xs n b i
    Cable.Duplex.read z m=(false,mode xs && !b) ∧
    z m=(b || mode xs) ∧ run z 9 (m-7)=b := by
  have h := observe B xs n b a (pairs B xs n b a) (offsetLength xs n)
  dsimp only at *
  rw [show valid (earlier xs n)=true from diagonal_ok _,Bool.and_true] at h
  refine ⟨h.1,h.2.1,?_⟩
  rw [h.2.2,h.2.1]
  cases b <;> cases mode xs <;> rfl

theorem effect (j : Bool) : Response (edited B xs n b (delay xs n) j)
    (time xs n+9*delay xs n) (mode xs && !b) := by
  have h := replace B xs n b a (pairs B xs n b a) (offsetLength xs n) j
  rw [predicate,show ((b || mode xs) &&
      ((change (false,mode xs && !b) j).1 == (change (false,mode xs && !b) j).2))=
      (mode xs && !b) by cases b <;> cases mode xs <;> cases j <;> rfl] at h
  exact h

theorem decoy (v : mode xs=true) :
    let q := clock B xs n false
    let i := delay xs n
    let m := cell B xs n i
    let z := atTrial B xs n false i
    q.row (age xs n) (q.tap (address xs.length n+1))=true ∧
    (∀j c w,q.parse (q.row (age xs n)) j (c::w)=false) ∧
    (∀t,run q.x t 2=pulse t) ∧ ¬Prefix.alarm.eventually q.x ∧
    Cable.Duplex.read z m=(false,true) ∧ z m=true ∧ run z 9 (m-7)=false ∧
    ∀j : Bool,Prefix.alarm.eventually (edited B xs n false i j) ∧
      ∃t,lost (edited B xs n false i j) t := by
  have e := signal B xs n false a
  have g := verdict B xs n false a
  rw [v] at e g
  refine ⟨e,miss B xs n,(allTime B xs n a).2.1,
    fun h => Bool.false_ne_true ((result B xs n false a).mp h),g.1,g.2.1,g.2.2,?_⟩
  intro j
  have r := effect B xs n false a j
  rw [v] at r
  exact ⟨r.1.mpr rfl,r.2.1.mpr rfl⟩

end Rule30.SparseTag.Tide.Duplex.Challenge
