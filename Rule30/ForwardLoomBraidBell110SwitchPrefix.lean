import Rule30.ForwardLoomBraidBell110SwitchPeriod

namespace Rule30.ForwardLoom.Braid.Bell110Dock.Switch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap stage allowed)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

open Holly.Home (Flight issue label)
open Bell110Dock.Cert (launch detector)

def ideal (y : Row) := Holly.pack (issue 5785 (lift previous) y) 7

variable {x y z : Row} {f : Feed} {s : Phase} {n t : Nat} {o : Cmd}

theorem clean (y : Row) : Flight (ideal y) 5785 7 (lift previous) y :=
  ⟨by decide,Holly.packed _ _⟩

theorem idealSame (a b : Row) (l : t≤68984) :
    run (ideal a) t (-850)=run (ideal b) t (-850) := by
  apply light_cone
  intro j g _
  rw [ideal,ideal,Holly.pack,Holly.pack]
  split
  · apply issueSame _ (by assumption)
    intro i u v
    omega
  rfl

def wire (s : Phase) := decide (s≠.rise)

theorem Round.agree (g : Round x o s y) (h : Raw z (wire s)) (l : t≤69024) :
    run x t sensor=run z t sensor := by
  by_cases a : t<40
  · apply light_cone
    intro j b u
    unfold sensor at b u
    have e := g.1 (j+9) (by omega)
    have k := h.1.1 (j+9) (by omega)
    rw [view,show (-9:Int)+(j+9)=j by omega] at e k
    apply e.trans
    apply Eq.trans _ k.symm
    apply fixedSame (by omega)
    intro i r w
    omega
  by_cases p : t=1331
  · subst t
    have q := flightPulse g.flight
    rw [see] at q
    exact q.trans (Eq.trans (by cases s <;> decide) h.pulse.symm)
  have e {v : Row} {i : Holly.Value} {u : Row}
      (q : Flight (flying v) 5785 i (lift previous) u) :
      run v t sensor=run (ideal u) (t-40) (-850) := by
    have d := compareFlight q (clean u) (t:=t-40) (by omega) (by omega)
    rwa [see,Nat.add_sub_of_le (by omega)] at d
  exact (e g.flight).trans ((idealSame _ _ (by omega)).trans (e h.flight).symm)

theorem Round.early (g : Round x o s y) (l : t<69013) :
    mark x t ↔ t=1321 ∧ s=.rise := by
  have h := starts (wire s) (fun _ => false)
  have q : mark x t ↔ mark (Bell110Dock.board (wire s) (fun _ => false)) t := by
    apply forall_congr'
    intro i
    change run x (t+i.val) sensor=_ ↔ run _ _ _=_
    rw [g.agree h (by omega)]
  rw [q,Cert.vertical h,Nat.mod_eq_of_lt (by omega)]
  simp [wire]

theorem Round.shows (g : Round x o .rise y) :
    Cert.detector.fires (run x 1321) := by
  have u : Holly.Home.Corridor (Cert.launch x) 5785 0 := g.flight.launching.free
  obtain ⟨_,z,a,b⟩ := u
  have r0 := a.raw.after 316 (m:=363) (by decide)
  rw [Cert.fires]
  intro i l
  have r := r0 (344+i) (by omega)
  rw [show (-732:Int)+↑(316:Nat)+↑(344+i:Nat)= -72+↑i by omega] at r
  have p := Ruler.same b 316 (-388+↑i) (by unfold Holly.Home.rail;omega)
  rw [Ruler.frame,Ruler.frame,show (-388:Int)+↑i+↑(316:Nat)= -72+↑i by omega,
    Cert.launched,view_run,←run_add,view,show (-818:Int)+(-72+↑i)= -890+↑i by omega] at p
  exact (Cert.seen ⟨i,l⟩).symm.trans (r.trans p.symm)

end Rule30.ForwardLoom.Braid.Bell110Dock.Switch
