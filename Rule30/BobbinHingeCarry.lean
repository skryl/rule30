import Rule30.BobbinHingeDrive

/-! After the selected head, the negative branch resumes the exact first output of an arbitrary proved-surviving tape, with all relative phases preserved. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Tape State phase scan turns stamp)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
set_option Elab.async false
set_option maxRecDepth 12000

open Fifo.Gear
open Fifo.Gear.Counter.Exit (rounds)
variable (q : Job) (f : Word → Bool) (x : Word)

theorem monotone (w : Word) {i j : Nat} (h : i≤j) : stamp w i≤stamp w j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [stamp]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem laterSweep (a : Bool) : probe q<resume q a := by
  have v : rounds q.laps≤q.depth := by
    apply Nat.le_of_not_gt
    intro z
    have h : resume q true≤final q := Nat.le_trans (monotone (base q true) z)
      (Nat.le_of_eq (Counter.Coda.fourth q.laps q.program true).1)
    have e := (selected q true).1
    rw [blankAt (j:=probe q) (stops q) (Nat.le_trans h (Nat.le_add_right _ _))] at e
    exact (show (none : Option Bool)≠some true from by decide) e
  have g := monotone (base q a) (Nat.succ_le_succ v)
  change stamp (base q a) (rounds q.laps+1)≤resume q a at g
  obtain ⟨e,_,h⟩ := Counter.Coda.fourth q.laps q.program a
  change stamp (base q a) (rounds q.laps)=final q at e
  change line source (base q a) (final q)=_ at h
  rw [stamp,e,h,List.length_append,Counter.cellLength,show Counter.size false=12765 from rfl] at g
  unfold probe
  omega

theorem nextAt (x : Word) : control q f x.length<restart q f x :=
  Nat.add_lt_add_left (laterSweep q (f x)) _

theorem continued (e : f x=false) (k : Nat) :
    phase (restart q f x+k)=phase (q.destination.length+k) ∧
    line source (seed q f x) (restart q f x+k)=line source q.destination (q.destination.length+k) := by
  have g : phase (restart q f x)=phase q.destination.length := by
    rw [restart,aligned,e,(resumes q).1]
  have h : line source (seed q f x) (restart q f x)=line source q.destination q.destination.length := by
    rw [restart,tracks q f x (first q _),e,(resumes q).2]
  have a (m n : Nat) : phase (m+n)=phase m+phase n := Fin.ext (Nat.add_mod _ _ _)
  exact ⟨by rw [a,a q.destination.length,g],Fifo.Circuit.follows g h k⟩

theorem follows (e : f x=false) (k : Nat) :
    let p := task q f
    let r := restart q f x+k
    let i := q.destination.length+k
    time p x (launch p x)<time p x r ∧
    phase r=phase i ∧
    (∀j v,parsed p x r (now p x r) j v ↔ r=j ∧ v=line source q.destination i) ∧
    ∀t,¬Watched.alarm.fires (run (row p x) t) := by
  have a := forever (task q f) x e (restart q f x+k)
  have b := continued q f x e k
  refine ⟨earlier _ _ a (Nat.lt_of_lt_of_le (nextAt q f x) (Nat.le_add_right _ _)),
    b.1,?_,quiet _ _ e⟩
  intro j v
  rw [unique _ _ a,←b.2]
  rfl


end Rule30.ForwardLoom.Bobbin.Hinge
