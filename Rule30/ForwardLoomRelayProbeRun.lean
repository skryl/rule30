import Rule30.ForwardLoomRelayProbePlan

/-! A first hit or permanent silence on all finite inputs,
including the empty input. Every input uses its own actual Queue. -/
namespace Rule30.ForwardLoom.RelayAll.Probe
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (program)
open Focus.Path (state live elapsed)

theorem installed (w : Word) : code.row w=(clock w).x := ProbePlan.installed pick w

theorem loaded (w : Word) : (clock w).Loaded program := ProbePlan.loaded _ _

theorem moving (w : Word) (i : Nat) (h : live program w (i+1)) :
    let c := clock w
    let n := elapsed program w i
    let s := state program w i
    c.State s n ∧ c.parse (c.row n) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ d,c.RawMove [1,1,2] (c.row n) d ↔ d=t) ∧
        n+t=elapsed program w (i+1) ∧ c.State (CTS.next s) (n+t) :=
  Focus.Path.move (loaded w) rfl h

theorem after (w : Word) :
    state program w w.length=Focus.cfg program (Focus.address w) (unpack (writes 0 w)) := by
  have g := Focus.complete program w []
  rw [List.append_nil,List.nil_append,batch] at g
  exact g

theorem endpoint (w : Word) :
    let s := pick w
    let c := clock w
    let a := state program w w.length
    c.State a s.age ∧ c.parse (c.row s.age) s.address a.tape=true ∧
      c.tap (s.address+1)+↑s.ticks=s.tap ∧
      opening w s.tap=c.row s.age (c.tap (s.address+1)) ∧
      a.tape=unpack (writes 0 w) := by
  dsimp only
  rw [after]
  refine ⟨⟨_,rfl,arrives w⟩,?_,(pick w).position _,?_,rfl⟩
  · exact ((clock w).parsed (arrives w) ..).mpr ⟨rfl,rfl⟩
  rw [opening,code,ProbePlan.encoded]
  exact (pick w).contact _

def received (w : Word) := decide (opening w (pick w).tap=(pick w).sense)

theorem bit (w : Word) :
    received w=decide ((unpack (writes 0 w)).head?=some true) := by
  rw [received,opening,code,ProbePlan.encoded]
  exact decide_eq_decide.mpr ((pick w).head _ _ (arrives w))

theorem verdict (w : Word) : (pick w).outcome (received w)=.first ↔ marked w := by
  rw [bit]
  exact classify w

theorem result (w : Word) :
    (marked w → Rotor.Front.Pair.Compass.Queue.Flare.first (code.row w) (pick w).signal) ∧
    (¬marked w → ¬rings (code.row w)) := by
  rw [←verdict,received,opening,code,ProbePlan.encoded]
  exact (pick w).report _

theorem exact (w : Word) : Prefix.alarm.eventually (code.row w) ↔ marked w := by
  rw [Prefix.hears]
  by_cases h : marked w
  · exact iff_of_true ((result w).1 h).rings h
  exact iff_of_false ((result w).2 h) h

theorem observer (w : Word) :
    Prefix.alarm.eventually (code.row w) ↔ ∃ i,(clock w).RawReport [1,1,2] 1 i 0 :=
  (exact w).trans ((clock w).rawObserver (p:=Relay.target) (loaded w) rfl)

theorem stateAt (w : Word) (u v : List Switch.Command) (e : commands 0 w=u++v) :
    let s := pick w
    let y := run (code.row w) (s.dataTick+312*u.length)
    let z := u.foldl Switch.applyTo (s.init (received w))
    y (s.center v+4)=decide (z=.first) ∧ y (s.center v+2)=decide (z=.third) := by
  dsimp only
  rw [received,opening,code,ProbePlan.encoded]
  exact (pick w).current _ u v e

theorem trial (w : Word) :
    let s := pick w
    (s.outcome (!received w)=.first →
      Rotor.Front.Pair.Compass.Queue.Flare.first (changed w) (s.signal-s.ticks)) ∧
    (s.outcome (!received w)≠.first → ¬rings (changed w)) := by
  dsimp only
  rw [received,changed,opening,code,ProbePlan.encoded]
  exact (pick w).trial _

end Rule30.ForwardLoom.RelayAll.Probe
