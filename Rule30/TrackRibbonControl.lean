import Rule30.TrackRibbonSource

/-! Reset the first generated second Y1. The two X1 records preceding
it remain present. The new complete Y tape loses exactly twelve bits.
The following X stream is exactly the result of passing this altered
tape through the original eight rules at the same starting phase. -/
namespace Rule30.TrackRibbon
open Watched.Control.Seven.Edge.Sound
open RelayGate
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 3100

def lead (c : Bool) : Group := (false,false,true,c)
def amount (gs : List Group) := 8*(gs.length+1)+2

def experiment (x : Row) (m : Nat) :=
  let n := 8*(m+1)+2
  add (banks (repeatCut (focus x n 4))) (collect (edited x n 4) (Fold.letter 4+2) n 8 m)

theorem enter (gs : List Group) (b c : Bool) :
    pending (install (input (lead c::gs) b)) (amount gs) 4 (true::true::c::c::feed gs b) 0 := by
  rw [install,layout]
  have h := initial (feed (lead c::gs) b)
  rw [width,List.length_cons] at h
  exact h.skip (u:=[false,false,false,false]) (v:=true::true::c::c::feed gs b)

theorem isolated (gs : List Group) (b c : Bool) :
    let x := install (input (lead c::gs) b)
    let n := amount gs
    let z := Fold.address n 4
    let t := Fold.letter 4+2
    run x t (z+2)=true ∧ (∀j,edited x n 4 j≠run x t j ↔ j=z+2) ∧
    (alarmBit.eventually (edited x n 4) ↔ ¬alarmBit.eventually x) := by
  have h := enter gs b c
  have q := h.read rfl
  simp only [sample,shown,Prod.mk.injEq] at q
  have e := q.2.2.2.2.2.1
  rw [raw,show ∀z : Int,z+1+1=z+2 by intro;omega] at e
  have z := switch h (by
    simp only [amount,List.length_cons,width];omega)
  refine ⟨e,?_,?_⟩
  · intro j
    by_cases l : j=Fold.address (amount gs) 4+2 <;> simp [edited,Recurrent.toggle,l]
  dsimp only
  rw [z.1,z.2,Bool.eq_false_iff]

theorem reduced (gs : List Group) (b c : Bool) :
    let w := input (lead c::gs) b
    let v := true::burst gs
    experiment (install w) gs.length=
      ((Code.epoch (source w) 4).tape,TrackKiln.ledger v,Weave.input (Track.thin v)) := by
  let x := install (input (lead c::gs) b)
  let n := amount gs
  have h := enter gs b c
  have q : Posted (prior x n 4) n 8 (feed gs b) true := by
    have e := (opposite h).2.skip (u:=[true,c,c]) (v:=feed gs b)
    rw [show Fold.parity [true,c,c]=true by cases c <;> rfl] at e
    exact e
  have z : collect (edited x n 4) (Fold.letter 4+2) n 8 gs.length=report (burst gs) true := by
    rw [←agrees,after _ _ _ _ _ (by decide)]
    exact q.all _
  have d := clipped (r:=focus x n 4) (w:=false::false::false::false::
    (Fold.stream (true::c::c::feed gs b) ++ [true])) h
  dsimp only
  rw [expanded]
  change add (banks (repeatCut (focus x n 4))) (collect (edited x n 4) _ n 8 gs.length)=
    (Weave.input (true::true::burst gs),_,_)
  rw [d,z,add,report,←even,sift]
  simp only [Weave.input,TrackKiln.ledger,List.flatMap_cons,List.flatMap_nil,List.append_assoc,
    List.nil_append]

def midway (v : Word) : CTS.Config (Weave.program (Track.machine program).compile) :=
  ⟨Weave.slot false,TrackKiln.ledger v⟩

theorem restart (v : Word) :
    Code.pass (midway v)=Weave.start (Track.machine program).compile (odd v,Track.thin v) := by
  have d : midway v=Code.pass (Weave.start (Track.machine program).compile (false,v)) := by
    rw [Weave.first]
    unfold midway Weave.pivot
    rw [←TrackKiln.middle program v]
    rfl
  rw [d,Weave.first,Weave.second]
  change Weave.start _ (Weave.turn (Track.machine program).compile (false,v))=_
  rw [Weave.Machine.exactly,Track.halve]
  rfl

theorem deletion (gs : List Group) (b c : Bool) :
    let w := input (lead c::gs) b
    let m := experiment (install w) gs.length
    let z := midway (true::burst gs)
    m.1=(Code.epoch (source w) 4).tape ∧
    (Code.epoch (source w) 5).tape=TrackKiln.Y true ++ z.tape ∧
    m.2.1=z.tape ∧ m.2.2=(Code.pass z).tape := by
  have t := congrArg (fun s => s.2.1) (actual (lead c::gs) b)
  dsimp only [sourceTapes,report] at t
  dsimp only
  rw [reduced,t,restart]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Rule30.TrackRibbon
