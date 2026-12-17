import Rule30.PentaTollSwiftBootSoloBounceCell
import Rule30.PentaTollSwiftBootSoloBounceGap

/-! At every active packet the three readings of site 5 alone
determine the reversal report. The same station clock excludes
spurious registrations between packets. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

def event (x : Row) (t : Nat) := Sync.Signal x t ∧ run x t 5=false ∧
  run x (t+2) 5=true ∧ run x (t+69538) 5=false

variable {x : Row}

theorem formula (q r s : Bool) :
    ((!q && r)=true ∧ s=true) ↔
    (q=false ∧ (q ^^ r)=true ∧ (!((!q || !r) && s))=false) := by
  cases q <;> cases r <;> cases s <;> decide

theorem Active.pair (h : Active x) :
    (run x 3 3=true ∧ run x 69538 3=true) ↔
      x 5=false ∧ run x 2 5=true ∧ run x 69538 5=false := by
  have k := h.advance.1
  rw [show 69538=69537+1 by decide,run_add,h.lamps.2.2,k.lamps.1,h.gate.2,k.gate.1,h.advance.2]
  exact formula _ _ _

theorem Active.single (h : Active x) (t : Nat) : event x t ↔ close x (t+3) := by
  rw [event,h.timed.aligned,measured h.timed]
  have r (j : Nat) := (h.always j).pair
  simp only [←run_add,show ∀j,69537*j+69538=69537*(j+1)+1 by intro j;omega] at r
  constructor
  · rintro ⟨⟨j,rfl⟩,m⟩
    exact ⟨j,rfl,(r j).mpr (by rw [show 69537*(j+1)+1=69537*j+69538 by omega];exact m)⟩
  rintro ⟨j,u,g⟩
  have a : t=69537*j := by omega
  rw [a,show 69537*j+69538=69537*(j+1)+1 by omega]
  exact ⟨⟨j,rfl⟩,(r j).mp g⟩

theorem initialActive (b : Bool) (w : List Bool) :
    Active (run (Bounce.board w b) 344) := by
  rw [Bounce.board,p.installed]
  have v := warm p.tape false (Attach.input b w)
  exact ⟨false,b,v⟩

theorem three (b : Bool) (w : List Bool) (t : Nat) :
    let x := Bounce.board w b
    reportAt true (run x t) ↔ event (run x 344) t :=
  (detector b w t).trans ((initialActive b w).single t).symm

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse
