import Rule30.PentaSpliceSignalRetry

/-! In the silent installation every genuine OR admission is
low. Toggling its generated cell at any one of those attempts
produces a positive stationary alarm. -/
namespace Rule30.Penta.Splice.Signal.Retry
open Chime Chime.Trials
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false
variable {n k : Nat}

def low (n : Nat) : Source :=
  ⟨silent,3*n+3,⟨by omega,by intro j _;simp [silent,Trials.control,
    show (j+(3*n+3))%3=j%3 by omega]⟩,Trials.test⟩

theorem quiet (n i : Nat) : (low n).Clear false i := fun j _ => no j

theorem negative (n : Nat) :
    Pin.Passage.Verdict (fun t => run (row (low n) false) t 2) false (due (low n)) := by
  have h := record (low n) false
  rw [clear (quiet n _)] at h
  exact h

theorem attempt (l : 3*k+2<2*(3*n+3)) :
    let u := low n
    let i := 3*k+2
    run (row u false) (195*i+13) (spot u i-4)=false ∧
    Pin.Passage.Verdict (Fork.movie u false i) true (due u) := by
  let u := low n
  let i := 3*k+2
  have g : i<2*u.r := l
  have v : (bit u i || u.tape.stateAt false i)=false := congrArg Prod.snd (miss k)
  have h := quiet n i
  have e := Fork.receive h g
  have b : Fork.event u false i (Fork.changed u false i) i=true := by
    rw [Fork.current,Fork.changed,v]
    simp [u,mode,low,silent,i,Trials.control,Trials.test,show (3*k+2)%3=2 by omega]
  rw [(Fork.counted ..).mpr ⟨i,g,b⟩] at e
  exact ⟨(trace h g).2.2.1.trans v,e⟩

theorem matched (n : Nat) :
    due (low n)=due (late n) ∧ spot (low n) 0=spot (late n) 0 ∧
    (∀k,k<n → run (row (late n) false) (195*(3*k+2)+13) (spot (late n) (3*k+2)-4)=false) ∧
    run (row (late n) false) (195*(3*n+2)+13) (spot (late n) (3*n+2)-4)=true ∧
    Column.detects (row (late n) false) ∧ ¬Column.detects (row (low n) false) := by
  refine ⟨rfl,rfl,fun k l => ?_,?_,?_,?_⟩
  · rw [offer (Nat.le_of_lt l),decide_eq_false (by omega : k≠n)]
  · rw [offer (Nat.le_refl n),decide_eq_true rfl]
  · exact (retry n).1.detects.mpr rfl
  exact fun h => Bool.false_ne_true ((negative n).detects.mp h)

end Rule30.Penta.Splice.Signal.Retry
