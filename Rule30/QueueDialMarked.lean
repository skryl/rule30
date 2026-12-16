import Rule30.QueueDialTrain

/-! The rank, date, appendant count and extent of the prepared
patch depend on the free digits only. The final raw symbol selects
the value in the inverse boundary. This compiler is specialized to
a single predicted opportunity, not a search for unknown marks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Train
open Compass.Pulse (Word)
open Crossing (sourceClock setup bank report)
open Flare.Focus.Path (live)

def rank (xs : Word) := count xs+1
def epoch (xs : Word) :=
  Binary.age (count xs) (generated xs)-Binary.age 0 (input xs true)
def ticks (xs : Word) := 2*epoch xs
def board (xs : Word) (v : Bool) := setup (rank xs) (ticks xs) v

def unpack : Word → Word
  | [] | [_] | [_,_] => []
  | b::_::c::xs => b::unpack (c::xs)

def encoding := Crossing.encodeBy (fun w => rank (unpack w)) (fun w => ticks (unpack w))
  (fun w => w.getLast?.getD false)

variable (xs : Word) (v : Bool)

theorem recover : unpack (input xs v)=xs := by
  induction xs with
  | nil => cases v <;> rfl
  | cons b xs ih =>
    change unpack (b::false::input xs v)=b::xs
    have p : input xs v≠[] := by cases v <;> simp [input,last]
    cases e : input xs v with
    | nil => exact False.elim (p e)
    | cons c ys =>
      rw [unpack]
      rw [e] at ih
      rw [ih]

theorem enough (l : 289≤xs.length) : 580≤rank xs := by unfold rank count;omega

theorem installed (l : 289≤xs.length) : encoding.row (input xs v)=board xs v := by
  have a : (input xs v).getLast?.getD false=v := by cases v <;> simp [input,last]
  rw [encoding,Crossing.placedAt,recover,a]
  · rfl
  rw [recover]
  exact enough xs l

theorem timing : Binary.elapsed program (input xs true) (count xs)=epoch xs := by
  have h : (atStep xs true (count xs)).tape=generated xs := by rw [head];rfl
  unfold Binary.elapsed
  change Binary.age _ (atStep xs true (count xs)).tape-_=_
  rw [h]
  rfl

variable (l : 289≤xs.length)
def clock (l : 289≤xs.length) :=
  sourceClock (rank xs) (ticks xs) v (enough xs l) (Binary.age 0 (input xs v))

theorem loaded : Binary.Loaded (clock xs v l) program := Crossing.mounted _ _ _ _ _

theorem advance (i : Nat) (a : live program (input xs v) (i+1)) :
    let c := clock xs v l
    let u := Binary.elapsed program (input xs v) i
    let s := atStep xs v i
    Binary.State c s u ∧ Binary.parse c 2 (c.row u) i s.tape=true ∧
    ∃ k,0<k ∧ (∀d,Binary.Move c [2,0] (c.row u) d ↔ d=k) ∧
      u+k=Binary.elapsed program (input xs v) (i+1) ∧
      Binary.State c (CTS.next s) (u+k) :=
  Binary.move (loaded xs v l) rfl a

theorem markedContact :
    let c := clock xs true l
    let u := epoch xs
    let s := atStep xs true (count xs)
    s.tape=generated xs ∧ s.tape.head?=some true ∧
    Binary.State c s u ∧ Binary.parse c 2 (c.row u) (count xs) s.tape=true ∧
    Binary.Mark c [2,0] 1 (c.row u) ∧ c.tap (count xs+1)+↑(c.P*u)=bank (ticks xs)+6 ∧
    c.row u (c.tap (count xs+1))=true ∧
    ∀ i<count xs, ¬Binary.Report c [2,0] 1 i 0 := by
  have a := advance xs true l (count xs) (active xs true)
  dsimp only at a ⊢
  rw [timing] at a
  have h : (atStep xs true (count xs)).tape=generated xs := by rw [head];rfl
  have q := Crossing.tapAt (rank xs) (ticks xs) true (enough xs l)
    (Binary.age 0 (input xs true))
  refine ⟨h,(firstMark xs).2,a.1,a.2.1,(Binary.marked _ (p:=target) a.1).mp (firstMark xs),
    q.1,?_,?_⟩
  · change run (setup (rank xs) (ticks xs) true) (ticks xs)
      ((clock xs true l).tap (rank xs)+↑(ticks xs))=true
    have f : (clock xs true l).tap (rank xs)+↑(ticks xs)=bank (ticks xs)+6 := q.1
    rw [f]
    exact q.2
  intro i hi h
  apply (before xs true i hi).2
  exact (Binary.markedStep (clock xs true l) (p:=target) (loaded xs true l)
    (Binary.start _ (p:=program) (w:=input xs true) rfl) i).mpr h

include l
theorem event :
    (Crossing.read (board xs v) ↔ Halts CTS.next CTS.halted (source xs v)) ∧
    (Crossing.read (board xs v) ↔ Halts CTS.next target.marked (source xs v)) ∧
    (Crossing.read (board xs v) ↔ ∃i,Binary.Report (clock xs v l) [2,0] 1 i 0) := by
  have a : Crossing.read (board xs v) ↔ v=true := Crossing.verdict _ _ _ (enough xs l)
  have q := a.trans (sourceOutcome xs v).2.symm
  exact ⟨a.trans (sourceOutcome xs v).1.symm,q,
    q.trans (Binary.observer (clock xs v l) (p:=target) (loaded xs v l)
      (w:=input xs v) rfl)⟩

theorem yes :
    Watched.Control.Seven.Edge.Sound.Port.Vertical.first
      (Watched.Control.Seven.Edge.Sound.Port.Vertical.three (board xs true))
      (report (ticks xs)) := Crossing.firstThree _ _ (enough xs l)

theorem no (i : Nat) : ¬Watched.Control.Seven.Edge.Sound.Port.Vertical.three
    (board xs false) i := Crossing.noThree _ _ (enough xs l) i

theorem switchAt (w : Bool) :
    (∃i,triple (Crossing.changeAt (rank xs) (ticks xs) v w) i) ↔ w=true :=
  Crossing.intervention _ _ _ (enough xs l) _

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Train
