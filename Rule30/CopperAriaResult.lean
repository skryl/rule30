import Rule30.CopperAriaRepeat

/-! Any actual singleton return of compiled Mirror can be the direct physical sender. Different requested ranks give different installations. This is a scheduled family, and a contact on a general member need not coincide with a return. -/
namespace Rule30.Copper.Aria
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Bellows (terminal listen)
open Track.Mirror (tape)

/-- One actual terminal launch to one stationary detector.
The later observations here stay on that very same orbit. -/
structure Dispatch (r x y : Nat) : Prop where
  returned : terminal x y r
  designated : (rig r x y).command=r
  launched : date r x y r=(rig r x y).tick
  coincides : headSite r x y r=Chant.port (rig r x y)
  accepted :
    Refrain.accepts (clock r x y) (rig r x y).width (observed r x y r) r singleton=true
  actualHigh : run (row r x y) (date r x y r) (headSite r x y r)=true
  after : date r x y r<Chant.due (rig r x y)-12
  before : Chant.due (rig r x y)+1<date r x y (r+1)
  first : Watched.Control.First (row r x y) (Chant.due (rig r x y))
  broken : listen (row r x y) (Chant.due (rig r x y)-12)
  early : ∀t,t<Chant.due (rig r x y)-12 → ¬listen (row r x y) t
  rejected :
    ∀w,Refrain.accepts (clock r x y) (rig r x y).width (edited r x y) r (true::w)=false
  off : ∀t,¬Watched.alarm.fires (experiment r x y t) ∧
    ∀i : Nat,experiment r x y (t+13) (0-↑i)=experiment r x y t (0-↑i)
  continuing : ∀k,
    let j := r+40*k
    terminal x y j ∧ value r x y j=true ∧ value r x y (j+10)=true ∧
    value r x y (j+20)=true ∧
    ∀i,i<40 → value r x y (j+i)=true →
      ∃t,date r x y (j+i)≤t ∧ t+13<date r x y (j+i+1) ∧ listen (row r x y) t

theorem send {r x y : Nat} (h : terminal x y r) : Dispatch r x y := by
  obtain ⟨g,l,a,b,e⟩ := received h
  refine ⟨h,command h,authentic h,coincident h,original h,contact h,g,l,a,b,e,excludes h,disabled h,?_⟩
  intro k
  have u := Bellows.cycle h k
  have f := (three r x y (r+40*k)).mp (Track.Latch.sample Verse.P u)
  refine ⟨u,f.1,f.2.1,f.2.2,fun i s p => ?_⟩
  apply everyHigh h u (Nat.le_add_right _ _) s
  rw [High,head r x y,p]

theorem returns (x y : Nat) :
    Track.Mirror.halts x y ↔ ∃j,∀k,Dispatch (j+40*k) x y := by
  constructor
  · intro h
    obtain ⟨j,z⟩ := (Track.Latch.Script.correct Track.Mirror.program (Track.Mirror.start x y)).stable h
    exact ⟨j,fun i => send (z i).1⟩
  rintro ⟨_,e⟩
  exact (Track.Mirror.decides x y).mpr (Bellows.positive (e 0).returned)

theorem paired {x y : Nat} (h : x<y) :
    ∃j,∀k,let r := j+40*k
          Dispatch r x y ∧ rig r x y=rig r y x ∧ delta r x y=delta r y x ∧
          (∀t,¬Watched.alarm.fires (run (row r y x) t) ∧ ¬listen (row r y x) t) ∧
          Watched.alarm.eventually
            (Copper.flip (run (row r y x) (rig r y x).tick) (Chant.port (rig r y x))) := by
  obtain ⟨j,w⟩ := (returns x y).mp ((Track.Mirror.decides x y).mpr (Nat.le_of_lt h))
  exact ⟨j,fun k => ⟨w k,(swapped _ _ _).1,(swapped _ _ _).2,quietControl h _,controlEdit h _⟩⟩

end Rule30.Copper.Aria
