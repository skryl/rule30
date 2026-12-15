import Rule30.CompassGrowthCounterSwitchPeriod

/-!
The incoming program bit is the previous physical write. The same
two prepared control sites are used after either incoming state.
The outgoing bit supplies the successor label unless the machine
exits to HALT. Every suffix retains the same stationary detector.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch
open Stop (detector)

variable {k : Nat} (p : Program k) (m : Money) (b : Bool)

def row := record (stream p m) (count k m) b
def wire (t : Nat) := read (stream p m) (count k m) b t

theorem gate {t : Nat} (l : t<count k m) :
    let z := run (row p m b) t
    let j := site (count k m) t
    let pins := stream p m t
    z (j-2)=pins.low ∧ z (j-1)=pins.high ∧ z j=wire p m b t ∧
      step z (j-1)=wire p m b (t+1) ∧
      wire p m b (t+1)=transition p m t (wire p m b t) := by
  obtain ⟨a,d,e⟩ := Line.gate (stream p m) _ b l
  refine ⟨a,d,rfl,?_,?_⟩
  · change step (run (row p m b) t) _=step (run (row p m b) t) (site _ (t+1))
    rw [show site (count k m) (t+1)=site (count k m) t-1 by unfold site;omega]
  rw [wire,e]
  exact driven _ _

theorem observed {t : Nat} (l : t≤count k m) :
    wire p m b t=control p m b t := by
  induction t with
  | zero => exact Line.zero _ _ _
  | succ t ih => rw [(gate p m b l).2.2.2.2,ih (by omega),control]

theorem readout {t : Nat} (l : t<count k m) (a : (state p m b t).pc≠none) :
    let z := run (row p m b) t
    let j := site (count k m) t
    let d := candidate p m (t+1) (step z (j-1))
    state p m b t=candidate p m t (z j) ∧
      state p m b (t+1)=if release p m t (z j) then {d with pc := none} else d := by
  have f := (gate p m b l).2.2.2.1
  dsimp only
  rw [f,observed p m b l]
  have e : run (row p m b) t (site (count k m) t)=control p m b t :=
    observed p m b (Nat.le_of_lt l)
  rw [e,successor,active p m b t a,progress,control]
  exact ⟨rfl,rfl⟩

theorem alternate {t : Nat} (l : t<count k m) (v : Bool) :
    let j := site (count k m) t
    let z := run (row p m b) t
    let y := Growth.replace z j v
    (∀ i,i≠j → y i=z i) ∧
      step y (j-1)=transition p m t v ∧
      (detector.eventually y ↔ eval (commands (stream p m) t (count k m-t)) v=false) := by
  obtain ⟨a,_,e⟩ := Line.intervene (stream p m) (count k m) b (Nat.le_of_lt l) v
  refine ⟨a,?_,e⟩
  obtain ⟨g,d,_⟩ := gate p m b l
  let j := site (count k m) t
  let z := run (row p m b) t
  change localRule (Growth.replace z j v (j-1-1)) (Growth.replace z j v (j-1))
    (Growth.replace z j v (j-1+1))=_
  rw [show j-1-1=j-2 by omega,Int.sub_add_cancel,Growth.replace,if_neg (by omega),
    Growth.replace,if_neg (by omega),Growth.replace,if_pos rfl]
  rw [show z (j-2)=_ from g,show z (j-1)=_ from d]
  exact driven _ _

theorem equivalent :
    Halts (Two.step (machine p)) (Two.stopped (machine p)) (start m b k) ↔
      detector.eventually (row p m b) := by
  rw [complete,row,closed]
  exact (congrArg (· = false) (observed p m b (Nat.le_refl _)).symm).to_iff

theorem alarm (h : Halts (Two.step (machine p)) (Two.stopped (machine p)) (start m b k)) :
    detector.fires (run (row p m b) (209*count k m+26)) ∧
      ∀ t<209*count k m+26, ¬detector.fires (run (row p m b) t) :=
  timingAt _ _ _ ((observed p m b (Nat.le_refl _)).trans ((complete p m b).mp h))

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch
