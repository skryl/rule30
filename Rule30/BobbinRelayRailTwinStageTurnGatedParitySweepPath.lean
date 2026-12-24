import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepSensor

/-!
All positions come from bounded walking after a first local alert.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- For the first seven ticks after an odd alert walk two sites west.
Otherwise walk three sites west. After a total of 21 ticks, scan five
new rays per tick by walking four sites west. -/
def entry (z : Int) (p : Bool) (d : Nat) : Int :=
  z-3*↑d+(if p then ↑(min d 7) else 0)
def position (z : Int) (p : Bool) (w : Nat) : Int := entry z p 21-4*↑w
def date (t w : Nat) := t+21+w

def test (x : Row) (t : Nat) (z : Int) (p : Bool) (w : Nat) :=
  inspect p (bounded w) (window x (date t w) (position z p w))

def Alarm (x : Row) (t : Nat) (z : Int) (p : Bool) (w i : Nat) :=
  (∀v<w,test x t z p v=none) ∧ test x t z p w=some i

theorem speed (z : Int) (p : Bool) (d : Nat) :
    (entry z p (d+1)=entry z p d-2 ∨ entry z p (d+1)=entry z p d-3) ∧
    position z p (d+1)=position z p d-4 := by
  unfold position entry
  cases p <;> simp <;> omega

theorem alignedAt (t : Nat) (p : Bool) (w i : Nat) :
    position (site t (Head.front p)) p w-↑i=site (date t w) (ray w+i) := by
  unfold position entry site date ray
  cases p <;> simp [Head.front] <;> omega

theorem snapshot (x : Row) (t : Nat) (p : Bool) (w : Nat)
    (i : Nat) (l : i<5) :
    window x (date t w) (position (site t (Head.front p)) p w) i=
      layer x (date t w) (ray w+i) := by
  rw [window,Nat.mod_eq_of_lt l,alignedAt]
  rfl

variable {x : Row} {r w q d : Nat}

theorem sample (h : Contrast.Live x r) (l : ray w-1≤q) (e : d≤5) :
    layer x (date (endAt r) w+d) q=steps (cycle r) (49+(w+d)) q := by
  have a := Contrast.live (t:=11+(w+d)) (i:=q) h (by unfold ray at l;omega)
  rw [show 38+(11+(w+d))=49+(w+d) by omega,
      show Contrast.after r+(11+(w+d))=date (endAt r) w+d by
        unfold Contrast.after date;omega] at a
  exact a

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep
