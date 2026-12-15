import Rule30.CompassBellApertureSevenSoundSimulation

/-! The one-cell intervention is at the selected physical tap of the
first marked launch, in the row running the tag system itself. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Current
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry
open Tower.Sentry renaming flip → flipCell
open Flare
open SparseTag
open Fast (shape)

variable (xs : Bits) (n : Nat)

def edited (b : Bool) := Canal.Fork.cut (clock xs n b) (Tide.address xs.length n+1) (Tide.time xs n)

theorem erased :
    let q := clock xs n true
    ¬q.Mark prog.size 3 (Canal.Fork.viewed q (Tide.address xs.length n+1) (Tide.time xs n) 0) :=
  Canal.Fork.noMark (c:=clock xs n true) (n:=Tide.age xs n) (j:=Tide.address xs.length n)
    (v:=[false,false,false]++stream (Depth.arm ((3*Ratio.half n+1)/2) false++
      Depth.group ((Ratio.half n+1)/2))) (positiveRank xs n)
    (Canal.Fork.contrast (t:=Tide.time xs n) (d:=0) (m:=Tide.age xs n) rfl) _ _

theorem flip (b : Bool) :
    edited xs n b=flipCell (run (physical xs n b) (Tide.time xs n)) (port xs n) := by
  rw [edited,Canal.Fork.cut,positioned];rfl

theorem single (b : Bool) (i : Int) :
    edited xs n b i≠run (physical xs n b) (Tide.time xs n) i ↔ i=port xs n := by
  by_cases h : i=port xs n <;> simp [flip,flipCell,Tower.trial,h]

theorem free (b : Bool) {y : Row}
    (h : ∀i<port xs n,y i=run (physical xs n b) (Tide.time xs n) i) (j : Nat) :
    Shell.Input (view y j) (Shell.base (Tide.time xs n) (0+j)) (y (port xs n)) := by
  have g := (Shell.across (entered xs n b) j).1
  rw [Sound.live] at g
  have e : Shell.base (Tide.time xs n) (0+j)+33-533*↑j=port xs n := by
    unfold port Shell.base Shell.distance Canal.site;omega
  have w := Shell.same (y:=view y j) g (fun _ l => h _ (by omega))
  exact ⟨w.1,by rw [view,e]⟩

theorem switched (b : Bool) (j : Nat) :
    Shell.Input (view (edited xs n b) j) (Shell.base (Tide.time xs n) (0+j)) (!b) := by
  have v : ∀ i<port xs n,edited xs n b i=run (physical xs n b) (Tide.time xs n) i := by
    intro i l
    rw [flip,flipCell,Tower.trial,if_neg (by omega)]
  have g := free xs n b v j
  rw [show edited xs n b (port xs n)=(!b) by
    rw [flip,flipCell,Tower.trial,if_pos rfl,(signal xs n b).2]] at g
  exact g

theorem reversal (b : Bool) (j : Nat) :
    alarmBit.eventually (view (edited xs n b) j) ↔ b=false :=
  (Shell.control (switched xs n b j)).1.trans (iff_of_eq (Bool.not_eq_true' b))

theorem sustained (j : Nat) :
    Landing.InPhase (view (edited xs n true) j) (Tide.time xs n) :=
  Shell.kept (switched xs n true j)

theorem induced (j : Nat) :
    let y := view (edited xs n false) j
    let r := date xs n+1677*j-Tide.time xs n
    alarmBit.fires (run y r) ∧ ∀i<r,face (run y i)=beat (Tide.time xs n+i) := by
  rw [show date xs n+1677*j=Shell.date (Tide.time xs n) (0+j) by unfold date Shell.date;omega]
  exact Shell.changed (switched xs n false j)

theorem absent (j : Nat) : ¬alarmBit.eventually (view (edited xs n true) j) :=
  fun h => Bool.false_ne_true ((reversal xs n true j).mp h).symm

theorem veto :
    let q := clock xs n true
    let i := Tide.index xs.length n
    let t := Tide.time xs n
    q.RawReport (shape prog) 3 i 0 ∧
    (∀j<i,¬q.RawReport (shape prog) 3 j 0) ∧
    Canal.Age.Run prog q 0 i (Tide.age xs n) ∧
    q.Mark prog.size 3 (q.row (Tide.age xs n)) ∧
    ¬q.Mark prog.size 3 (Canal.Fork.viewed q (3*i+1) t 0) ∧
    ∀j,Break (view q.x j) (date xs n+1677*j) ∧
      Landing.InPhase (view (Canal.Fork.cut q (3*i+1) t) j) t ∧
      ¬alarmBit.eventually (view (Canal.Fork.cut q (3*i+1) t) j) := by
  have a := earlier xs n
  refine ⟨a.1,a.2.1,a.2.2.1,a.2.2.2,erased xs n,fun j => ⟨?_,sustained xs n j,absent xs n j⟩⟩
  have z := precise xs n true j
  rw [encoded] at z
  exact z

theorem continuing :
    let q := clock xs n false
    (∀i,¬q.RawReport (shape prog) 3 i 0) ∧
    (∀i,∃j≥i,Tide.writes (tape xs n false j)) ∧
    (∀j,Rings (view q.x j)) := by
  refine ⟨fun i u => (Tide.sustained xs n i).2 ((reports xs n false i).mp u),Tide.recurring xs n,?_⟩
  exact fun j => Shell.silent (Shell.across (entered xs n false) j)

end Rule30.Watched.Control.Seven.Edge.Sound.Current
