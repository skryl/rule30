import Rule30.CouplerCorridorSwitch

/-! Exact all-time answers on the constructed corridor. A
separate causal comparison flips just the offered data cell. -/
namespace Rule30.Coupler.Corridor.Terminal
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Center (word_bit driven)
open Center.Reverse (word crop short)
open Center.Masks (word_next)
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option Elab.async false

variable {x : Row} {a : Int} {m t n : Nat} {b : Bool}

variable {D : Nat}
open Column.Heartbeat (intact breaks)

theorem Offered.exact (h : Offered x D b) (v : 0<D) :
    rings (grow x D) ↔ b=false := by
  constructor
  · rintro ⟨t,u⟩
    by_cases l : t<length D
    · exact False.elim ((generated x D v).early (t:=t) (by unfold length at *;omega) u)
    exact h.received.result.mp
      ⟨t-length D,by rw [←run_add,Nat.add_sub_of_le (by omega)];exact u⟩
  intro l
  obtain ⟨t,u⟩ := h.received.result.mpr l
  exact ⟨length D+t,by rw [run_add];exact u⟩

theorem Offered.detected (h : Offered x D b) (v : 0<D) :
    Column.detects (grow x D) ↔ b=false := by
  rw [Column.equivalence (generated x D v).start.ready.armed,h.exact v]

theorem Offered.first (h : Offered x D false) (v : 0<D) :
    breaks (grow x D) (605*D+171) := by
  rw [Column.Heartbeat.first_miss (generated x D v).start.ready.armed,
    show 605*D+171+1=length D+(66+26*landing D) by unfold length landing;omega]
  exact Flare.first.shift (caught h.received)
    (fun _ _ => (generated x D v).early (by unfold length at *;omega))

theorem Offered.quiet (h : Offered x D true) (v : 0<D) :
    intact (grow x D) ∧ Rounds.Protected (run (grow x D) (length D+20)) (landing D+2) 10 := by
  rw [Column.Heartbeat.exact_clock (generated x D v).start.ready.armed,h.exact v,run_add]
  exact ⟨by decide,highGuard h.received⟩

theorem Offered.veto (h : Offered x D b) (v : 0<D) :
    rings (Copy.flip (run (grow x D) (length D)) (pin D)) ↔ ¬rings (grow x D) := by
  rw [show pin D=site (landing D)+27 by rw [atSite,pin];omega,
    h.received.toggle.result,h.exact v]
  cases b <;> decide

theorem free (v : 0<D)
    (k : Nat) (p : Chain (grow x D) 0 k t) (a : ¬Neutral (run (grow x D) t) (0+k)) :
    length D+20<t ∧ 5*D<k :=
  have z := (generated x D v).late p a
  by unfold length;omega

end Rule30.Coupler.Corridor.Terminal
