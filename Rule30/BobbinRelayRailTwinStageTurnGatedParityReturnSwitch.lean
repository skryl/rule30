import Rule30.BobbinRelayRailTwinStageTurnGatedParityReturnScale

/-!
The physical parity switch fires on the same orbit as the returning control.
For any odd i its date and site are independent of both j and the literal c.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def pulses (N i j : Nat) := 52+bias N+Bundle.credit i j+9
def tick (r : Nat) := 61+30*(r/2)
def site (r : Nat) : Int := ↑(tick r)-951

variable {N i j r n : Nat} {x : Tape} {c : Bool}

theorem scheduled (r : Nat) : tick r=28+15*r+Parity.delay (odd r) := by
  have v := stamp r
  unfold tick
  unfold date time at v
  omega

theorem east (x : Tape) (n t q : Nat) :
    Rule30.run (Double.config x n) t (↑t-908-↑q)=steps x t (n+1315+q) := by
  rw [Double.translate,←actual]
  congr 1
  omega

theorem sync (u : i≤N) (v : j≤N) (c : Bool) :
    Parity.Ready (steps (data N i j c) (28+15*pulses N i j))
      (depth N i j+1315) (odd (pulses N i j)) c := by
  obtain ⟨h,d⟩ := (ready u v c).across
  rw [steps_add]
  refine ⟨by omega,?_,h.forward.mark⟩
  have p (l : Nat) : past pulse (15*l)=train pulse [] l := by
    unfold past part
    rw [show 15*l%15=0 by omega,show 15*l/15=l by omega]
    rfl
  rw [Repeat.before,pulses,h.forward.train,p,d,cycles]

theorem edge (g : Parity.Ready (steps x (28+15*r)) (n+1315) (odd r) c) :
    Switch (Double.config x n) (tick r) (site r) (carry (odd r) c) := by
  obtain ⟨u,v,w⟩ := Parity.head g
  have h := sealed g
  unfold Parity.tail drop at h
  rw [←steps_add,←scheduled] at u v w h
  rw [←east] at u v w
  have p : site r%2=0 := by unfold site tick;omega
  suffices a : Junction (Rule30.run (Double.config x n) (tick r)) (site r) (carry (odd r) c)
    from ⟨a,repair p a⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro z l
    let k := (↑(tick r)-908-z).toNat
    unfold site at l p
    have e := h k (by unfold k;omega)
    rw [←east,show (↑(tick r):Int)-908-↑k=z by unfold k;omega] at e
    rw [e,stripe]
    simp only [Bool.toNat_true]
    unfold k
    by_cases a : z%2=0
    · rw [decide_eq_true a,decide_eq_true (by omega)]
    rw [decide_eq_false a,decide_eq_false (by omega)]
  · refine Eq.trans ?_ w;congr 1;unfold site;omega
  · refine Eq.trans ?_ v;congr 1;unfold site;omega
  refine Eq.trans ?_ u;congr 1;unfold site;omega

theorem paired (u : i≤N) (v : j≤N) (d : i%2=1) (c : Bool) :
    let t := 61+15*(bias N+61+i)
    Switch (initial N i j c) t (↑t-951) ((j != 0) && (!c)) := by
  have h := edge (sync u v c)
  have g : tick (pulses N i j)=61+15*(bias N+61+i) := by
    unfold tick pulses bias Bundle.credit
    cases j <;> simp <;> omega
  have q : carry (odd (pulses N i j)) c=((j != 0) && (!c)) := by
    unfold carry odd pulses bias Bundle.credit
    cases j <;> cases c <;> simp <;> omega
  rw [site,g,q] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
