import Rule30.LampStopBorrowToggleContactPatch
import Rule30.LampStopBorrowToggleReadMark

/-! No false alarm during conversion, even with a completely free
western program and an arbitrary eastern continuation. -/
namespace Rule30.LampStop.Borrow.Toggle.Contact
open HiddenTile (Strip)
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 80000000

private theorem start : ∀t : Fin 25,¬∀j : Fin 16,
    (HiddenTile.Relay.play patch t.val).testBit (84+j.val-t.val)=Probe.marker.testBit j.val := by
  decide +kernel

private theorem idle_empty : ∀b,∀t : Fin 24,
    Probe.core (idle b) (pulse false b 1) t.val=false := by decide +kernel

variable {x y : Row} {b : Bool}

theorem startup (h : Strip x (-120) 127 patch) (t : Nat) (l : t<25) :
    ¬Probe.detector.fires (run x t) := by
  intro z
  apply start ⟨t,l⟩
  intro j
  have a := HiddenTile.Relay.evolve h t (84+j.val-t) (by omega)
  rw [Ruler.frame,show -120+↑(84+j.val-t)+↑t= -36+↑j.val by omega] at a
  exact a.symm.trans ((Probe.fires _).mp z ⟨j.val,by omega⟩)

private theorem phase {a c : Word} (v : a.Valid)
    (h : Strip x (-23) 24 a.bits) (g : Strip (run x 24) (-23) 24 c.bits)
    (f : ∀i : Fin 24,Probe.core a c i.val=false) (t : Nat) (l : t<24) :
    ¬Probe.detector.fires (run x t) := by
  intro z
  have q := Probe.center z
  have e : Probe.core a c t=true := by
    rw [Probe.core,List.all_eq_true]
    intro i u
    have r := List.mem_range.mp u
    apply beq_iff_eq.mpr
    rw [←Watch.read v h g l r]
    exact q ⟨i,r⟩
  exact Bool.false_ne_true ((f ⟨t,l⟩).symm.trans e)

theorem quiet_entry (h : ∀i,i<7 → x i=launch y i) (e : x 7=b) (t : Nat) (l : t<97) :
    ¬Probe.detector.fires (run x t) := by
  by_cases u : t<25
  · exact startup (fixed h) t u
  have a : Strip (run x 25) (-23) 24 (idle b).bits := sites (stationary h e)
  have d : Strip (run x 49) (-23) 24 (pulse false b 1).bits := sites (second h e)
  have g : Strip (run x 73) (-23) 24 (pulse false b 2).bits := sites (third h e)
  by_cases p : t<49
  · rw [show t=25+(t-25) by omega,run_add]
    rw [show 49=25+24 by decide,run_add] at d
    exact phase (idle_valid b) a d (idle_empty b) _ (by omega)
  by_cases r : t<73
  · rw [show t=49+(t-49) by omega,run_add]
    rw [show 73=49+24 by decide,run_add] at g
    exact phase (valid false b 1) d g (Probe.inside false b 1) _ (by omega)
  rw [show t=73+(t-73) by omega,run_add]
  have q : Strip (run x 97) (-23) 24 (initial b).bits := by
    intro j k
    rw [enter h e _ (by omega)]
    exact face_sites _ _ j k
  rw [show 97=73+24 by decide,run_add] at q
  exact phase (valid false b 2) g q (Probe.inside false b 2) _ (by omega)

end Rule30.LampStop.Borrow.Toggle.Contact
