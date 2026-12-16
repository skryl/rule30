import Rule30.QueueDialRangePhysical

/-! Shifted windows include every ordinary tick from the new
initial row onward. Every genuine launch uses the shifted clock.
The marked tap is literally the bit driving the local gate. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Range
open Compass.Pulse (Word)
open Train (input)
open Watched.Control.Seven.Edge.Sound.Port.Vertical (three first)
open Flare.Focus.Path (live)

variable (p : Plan) (xs : Word) (v : Bool) (f : Fits p xs)

private theorem window (i : Nat) (e : 2≤i) :
    three (start p xs v) i ↔ three (master p v) (2*phase p xs+i) := by
  rw [three,three,start,←run_add,←run_add,←run_add,
    show 2*phase p xs+(i-2)=2*phase p xs+i-2 by omega,
    show 2*phase p xs+(i-1)=2*phase p xs+i-1 by omega]
  exact and_congr (iff_of_true e (by omega)) Iff.rfl

include f

theorem contactDate : 2*phase p xs+soundAt p xs=Crossing.report (date p) := by
  have e := within p xs f
  unfold soundAt Crossing.report Crossing.pairDate
  omega

theorem yes : Watched.Control.Seven.Edge.Sound.Port.Vertical.first
    (three (start p xs true)) (soundAt p xs) := by
  have a := Crossing.firstThree (index p) (date p) (high p)
  have h := contactDate p xs f
  have q := within p xs f
  have d : 2≤soundAt p xs := by unfold Crossing.report Crossing.pairDate at h;omega
  constructor
  · rw [window _ _ _ _ d,h]
    exact a.1
  intro i l e
  exact a.2 (2*phase p xs+i) (by omega) ((window p xs true i e.1).mp e)

omit f in
theorem no (i : Nat) : ¬three (start p xs false) i := by
  intro e
  exact Crossing.noThree _ _ (high p) _ ((window p xs false i e.1).mp e)

theorem event :
    (Crossing.read (start p xs v) ↔ Halts CTS.next CTS.halted (Train.source xs v)) ∧
    (Crossing.read (start p xs v) ↔ Halts CTS.next target.marked (Train.source xs v)) ∧
    (Crossing.read (start p xs v) ↔ ∃i,Binary.Report (clock p xs v f) [2,0] 1 i 0) := by
  have a : Crossing.read (start p xs v) ↔ v=true := by
    cases v
    · exact iff_of_false (fun ⟨i,h⟩ => no p xs i h) (by decide)
    exact iff_of_true ⟨_,(yes p xs f).1⟩ rfl
  have q := a.trans (Train.sourceOutcome xs v).2.symm
  exact ⟨a.trans (Train.sourceOutcome xs v).1.symm,q,
    q.trans (Binary.observer (clock p xs v f) (p:=target) (loaded p xs v f)
      (w:=input xs v) rfl)⟩

theorem advance (i : Nat) (a : live program (input xs v) (i+1)) :
    let c := clock p xs v f
    let u := Binary.elapsed program (input xs v) i
    let s := Train.atStep xs v i
    Binary.State c s u ∧ Binary.parse c 2 (c.row u) i s.tape=true ∧
    ∃ k,0<k ∧ (∀d,Binary.Move c [2,0] (c.row u) d ↔ d=k) ∧
      u+k=Binary.elapsed program (input xs v) (i+1) ∧
      Binary.State c (CTS.next s) (u+k) :=
  Binary.move (loaded p xs v f) rfl a

theorem marked :
    let c := clock p xs true f
    let u := Train.epoch xs
    let s := Train.atStep xs true (Train.count xs)
    c.P*u=wait p xs ∧
    Binary.State c s u ∧ Binary.parse c 2 (c.row u) (Train.count xs) s.tape=true ∧
    Binary.Mark c [2,0] 1 (c.row u) ∧
    c.tap (Train.count xs+1)+↑(c.P*u)=markSite p ∧
    c.row u (c.tap (Train.count xs+1))=true ∧
    ∀ i<Train.count xs, ¬Binary.Report c [2,0] 1 i 0 := by
  have a := advance p xs true f (Train.count xs) (Train.active xs true)
  dsimp only at a ⊢
  rw [Train.timing] at a
  refine ⟨rfl,a.1,a.2.1,(Binary.marked _ (p:=target) a.1).mp (Train.firstMark xs),
    address p xs true f,?_,?_⟩
  · change run (start p xs true) (wait p xs)
      ((clock p xs true f).tap (Train.rank xs)+↑(wait p xs))=true
    rw [address p xs true f]
    exact bit p xs true f
  intro i hi h
  apply (Train.before xs true i hi).2
  exact (Binary.markedStep (clock p xs true f) (p:=target) (loaded p xs true f)
    (Binary.start _ (p:=program) (w:=input xs true) rfl) i).mpr h

theorem erase :
    let c := clock p xs true f
    let x := Tower.trial (run c.x (wait p xs)) (markSite p) false
    ¬Binary.Mark c [2,0] 1 (fun i => x (i+↑(wait p xs))) := by
  let c := clock p xs true f
  have e : c.E+Train.epoch xs=Binary.age (Train.count xs)
      (true::false::Train.pairs (Train.ones xs)) := Train.positiveAge xs
  obtain ⟨_,_,_,_,a,b,_⟩ := marked p xs f
  apply Binary.noMark e
  constructor
  · change Tower.trial _ _ _ (c.tap (Train.count xs+1)+↑(c.P*Train.epoch xs)) ≠ _
    rw [a,Tower.trial,if_pos rfl,b]
    decide
  intro i h
  have q : c.tap (Train.count xs+1)+↑(wait p xs)=markSite p := a
  change Tower.trial _ _ _ (i+↑(wait p xs))=_
  rw [Tower.trial,if_neg (by omega)]
  rfl

def altered (p : Plan) (xs : Word) (v w : Bool) (i : Nat) :=
  if i<wait p xs then column (start p xs v) i else
    column (Tower.trial (run (start p xs v) (wait p xs)) (markSite p) w) (i-wait p xs)

theorem alteredTrace (w : Bool) :
    altered p xs v w=column (start p xs w) := by
  funext i
  by_cases h : i<wait p xs
  · have a := Crossing.changeTrace (index p) (date p) v (high p) w (2*phase p xs+i)
    have g := fitsTime p xs f
    rw [Crossing.changeAt,if_pos (by omega),column,column,run_add,run_add] at a
    rw [altered,if_pos h]
    exact a
  rw [altered,if_neg h,restore p xs v f w,column,column,←run_add,
    show wait p xs+(i-wait p xs)=i by omega]

theorem veto (i : Nat) : ¬triple (altered p xs true false) i := by
  rw [alteredTrace p xs true f false]
  rintro ⟨s,rfl,a,b,c⟩
  exact no p xs _ ⟨by omega,by rw [show s+2-2=s by omega];exact a,
    by rw [show s+2-1=s+1 by omega];exact b,c⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Range
