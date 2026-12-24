import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepFirst

/-!
The finite scan hands off directly to the first local enable on the chosen ray.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- At most five ticks following one control east, while watching the
other input just beside it. The selected tick is that input's first low.
The next value at the control's current site is the old western
neighbor XOR the control. -/
def Flash (x : Row) (t : Nat) (z : Int) (d : Nat) :=
  (∀e<d,Rule30.run x (t+e) (z+↑e+1)=true) ∧
  Rule30.run x (t+d) (z+↑d+1)=false ∧
  Rule30.run x (t+d+1) (z+↑d)=
    (Rule30.run x (t+d) (z+↑d-1) ^^ Rule30.run x (t+d) (z+↑d))

def Caught (x : Row) (t : Nat) (z : Int) (p : Bool) (w i : Nat) :=
  Alarm x t z p w i ∧
  ∃d≤5,Flash x (date t w) (position z p w-↑i) d ∧
    Rule30.run x (date t w+d) (position z p w-↑i+↑d)≠clock p (w+d) (ray w+i)

variable {x : Row} {p : Bool} {r q w i t d : Nat}

theorem firing (v : ∀e<d,Rule30.run x (t+e) (site t q+↑e+1)=true)
    (u : Rule30.run x (t+d) (site t q+↑d+1)=false) :
    Flash x t (site t q) d := by
  refine ⟨v,u,?_⟩
  rw [Rule30.run,Rule30.step,localRule,u,Bool.or_false]

theorem caught (h : Contrast.Live x r) (g : Split (cycle r) (cycle p.toNat) (ray w+i))
    (l : i<5) :
    Caught x (endAt r) (site (endAt r) (Head.front p)) p w i := by
  refine ⟨found h g l,?_⟩
  rw [alignedAt]
  let q := ray w+i
  let t := date (endAt r) w
  let read (d : Nat) := Rule30.run x (t+d) (site t q+↑d+1)
  have sameAt (d : Nat) (b : d≤5) : read d=clock p (w+d) (q-1) := by
    have a := sample (q:=q-1) (w:=w) (d:=d) h (by unfold q;omega) b
    have c : q≥1 := by unfold q ray;omega
    unfold read
    rw [show site t q+↑d+1=site (t+d) (q-1) by unfold site;omega]
    exact a.trans ((g.steps (49+(w+d))).same (q-1) (by unfold q ray;omega))
  obtain ⟨e,a,b⟩ := opens p w i l
  obtain ⟨d,f,u,v⟩ := Contrast.earliest read 5 ⟨e,a,(sameAt e a).trans b⟩
  refine ⟨d,f,firing v u,?_⟩
  rw [show site (date (endAt r) w) (ray w+i)+↑d=
      site (date (endAt r) w+d) (ray w+i) by unfold site;omega]
  change layer x (date (endAt r) w+d) (ray w+i)≠_
  rw [sample h (by omega) f]
  exact (g.steps (49+(w+d))).head

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep
