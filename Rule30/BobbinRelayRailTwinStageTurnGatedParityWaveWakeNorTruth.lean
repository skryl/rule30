import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeNorSites

/-!
The two physical neighbourhoods both realize NOR with fixed input conventions.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Three literal inputs and the next value of the rightmost lane.
The second form uses a complemented right input and a tied left input. -/
def Local (x : Row) (o d : Int) (mode : Bool) (t : Nat) (a b : Bool) :=
  let j := d + (if mode then 7 else 3 : Int)
  rail x o t (j-2)=(if mode then a else true) ∧
  rail x o t (j-1)=a ∧
  rail x o t j=(b ^^ mode) ∧
  rail x o (t+1) j=(!(a || b))

def Recurrent (x : Row) (o d : Int) (T p : Nat) (mode : Bool) :=
  ∀t≥start T p,∀a b : Bool,∃s,t≤s ∧ s<t+3*p+7 ∧ Local x o d mode s a b

variable {x : Row} {o d : Int} {T p t : Nat}

theorem direct (h : Toggle x o d T p)
    (v : Full (lane x o (d+2)) (lane x o (d+3)) (start T p) (2*p)) :
    Recurrent x o d T p false := by
  intro t u a b
  obtain ⟨s,k,l,A,B⟩ := v t u a b
  unfold start prime at u
  have w := reset h s (by unfold prime;omega)
  rw [A,B] at w
  refine ⟨s,k,by omega,?_⟩
  simp only [Local, Bool.false_eq_true,↓reduceIte,Bool.xor_false]
  rw [show d+3-2=d+1 by omega,show d+3-1=d+2 by omega]
  exact ⟨Write.Face.high h (by omega),A,B,w⟩

theorem fallback (h : Toggle x o d T (4*p))
    (w : Dry (lane x o (d+2)) (lane x o (d+3)) (start T (4*p))) :
    Recurrent x o d T (4*p) true := by
  intro t u a b
  have y : Anti (lane x o (d+2)) (start T (4*p)) (4*p) :=
    fun _ k => mirror h _ (by unfold start at k;omega)
  have g : Reset (lane x o (d+2)) (lane x o (d+3)) (start T (4*p)) :=
    fun _ k => reset h _ (by unfold start at k;omega)
  obtain ⟨s,k,l,A,B,C⟩ := tied y g w (block x o d _) u a b
  have e := (block x o d 0).2.2.2 s (by omega)
  rw [A,B,C] at e
  refine ⟨s,k,l,?_⟩
  simp only [Local,↓reduceIte,Bool.xor_true]
  rw [show d+7-2=d+5 by omega,show d+7-1=d+6 by omega]
  exact ⟨A,B,C,e.trans (by cases a <;> cases b <;> rfl)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
