import Rule30.LampStopBorrowToggleWriteEntry
import Rule30.LampStopBorrowToggleContact

/-!
A single generated bit selects the branch entering any Write suffix.
This also works after a reset. The intervention changes no command,
and the stationary detector stays quiet during the handoff.
-/
namespace Rule30.LampStop.Borrow.Toggle.Write.Finite
open HiddenTile (Strip)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {x : Row} {v : List Op} {s : Bool}

def pin (x : Row) := run x 142 (-10)
def change (x : Row) (b : Bool) := put (run x 142) (-10) b

theorem incoming (h : Fits x (install (.change flip :: v) s)) :
    Fits (run (run x 142) 2) (face (pulse true s 1) (west v)) := by
  have u := reaches h 6 (by simp;omega)
  rw [show 12*(Op.change flip :: v).length-6=12*v.length+6 by simp;omega,
    show record (source (.change flip :: v)) s 6=pulse true s 1 by cases s <;> rfl] at u
  rw [←run_add]
  exact u

theorem live (h : Fits x (install (.change flip :: v) s)) : pin x=s := by
  apply Contact.bit (s:=s)
  intro i l
  rw [incoming h _ (by omega)]
  exact face_sites _ _ _ l

theorem steer (h : Fits x (install (.change flip :: v) s)) (b : Bool) :
    Fits (run (change x b) 146) (install v (!b)) := by
  rw [show (146:Nat)=2+144 by rfl,run_add]
  exact enter (Contact.replace (incoming h) b)

private theorem still (h : Fits x (install (.change flip :: v) s)) (t : Nat)
    (l : t<2) : ¬Probe.Center (run (run x 142) t) := by
  rw [←run_add]
  let w := Op.change flip :: v
  intro m
  have y : Probe.Center (run (extended x w s) (142+t)) := by
    intro j
    rw [←agree h (by simp;omega)];exact m j
  have u := locate (fits x w s) 5 (22+t) (by omega) (by
    rw [show 24*5+(22+t)=142+t by omega];exact y)
  have q := Probe.inside true s 0 ⟨22+t,by omega⟩
  cases s <;> exact Bool.false_ne_true (q.symm.trans u)

theorem hushed (h : Fits x (install (.change flip :: v) s)) (b : Bool)
    (t : Nat) (l : t<146) : ¬Probe.detector.fires (run (change x b) t) := by
  by_cases z : t<2
  · intro alarm
    have a := Probe.center alarm
    apply still h t z
    intro i
    have m := a i
    rcases show t=0 ∨ t=1 by omega with rfl|rfl
    · rw [run,change,put,if_neg (by omega)] at m
      rw [run]
      exact m
    rw [run,run,Rule30.step,change,put,put,put,
      if_neg (by omega),if_neg (by omega),if_neg (by omega)] at m
    rw [run,run,Rule30.step]
    exact m
  rw [show t=2+(t-2) by omega,run_add]
  exact quiet (Contact.replace (incoming h) b) _ (by omega)

theorem edited (h : Fits x (install (.change flip :: v) s)) (b : Bool) (t : Nat) :
    Probe.detector.fires (run (change x b) t) ↔
      ∃n,∃l : n<v.length, t=146+288*n+96 ∧ v[n]=.read ∧ state (script v) (!b) n=true := by
  by_cases a : t<146
  · exact ⟨fun q => (hushed h b t a q).elim,fun ⟨_,_,_,_⟩ => by omega⟩
  have u := steer h b
  rw [show t=146+(t-146) by omega,run_add,exact_time u]
  constructor
  · rintro ⟨n,l,p,e,d⟩
    rw [raw u n (by omega)] at d
    exact ⟨n,l,by omega,e,d⟩
  rintro ⟨n,l,p,e,d⟩
  exact ⟨n,l,by omega,e,by rw [raw u n (by omega),d]⟩

end Rule30.LampStop.Borrow.Toggle.Write.Finite
