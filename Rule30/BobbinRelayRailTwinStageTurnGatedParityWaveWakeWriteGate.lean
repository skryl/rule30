import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWrite

/-!
The permanent zero lane opens a physical CNOT at every subsequent tick. The control changes between visits one lower half-period apart with exactly equal target values.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- The source a and target b are literal Rule 30 samples. The target
at the next tick is an XOR of these two samples. -/
def Gate (x : Row) (o d : Int) (t : Nat) (a b : Bool) :=
  rail x o t (d-1)=false ∧
  rail x o t (d-2)=a ∧
  rail x o t d=b ∧
  rail x o (t+1) d=(a ^^ b)

variable {x : Row} {o d : Int} {t T p : Nat}

theorem actual (z : rail x o t (d-1)=false) :
    Gate x o d t (rail x o t (d-2)) (rail x o t d) := by
  refine ⟨z,rfl,rfl,?_⟩
  have h := tick x o t (d-2)
  rw [show d-2+2=d by omega,show d-2+1=d-1 by omega,z,Bool.false_or] at h
  exact h

theorem controlled (a : Toggle x o d T (2*p)) (h : T≤t) :
    ∃r,t≤r ∧ r<t+2*p ∧ ∃b c,Gate x o d r c b ∧ Gate x o d (r+p) (!c) b := by
  obtain ⟨r,u,v,f,g⟩ := separation a h
  have q := actual (a r (by omega)).2
  have w := actual (a (r+p) (by omega)).2
  have y : rail x o r (d-2)≠rail x o (r+p) (d-2) := by
    intro e
    rw [q.2.2.2,w.2.2.2,e,f] at g
    contradiction
  have z : rail x o (r+p) (d-2)=(!rail x o r (d-2)) := by
    cases e : rail x o r (d-2) <;> cases j : rail x o (r+p) (d-2) <;> simp [e,j] at y ⊢
  refine ⟨r,u,v,_,_,q,?_⟩
  rw [z,←f] at w
  exact w

theorem reverse {a b : Bool} (z : Gate x o d t a b)
    (m : Toggle x o d T (2*p)) (h : T≤t) :
    Gate x o d (t+2*p) a (!b) := by
  have g := actual (m (t+2*p) (by omega)).2
  have k : rail x o (t+2*p) (d-2)=rail x o t (d-2) := by
    have l := g.2.2.2
    rw [(m t h).1,show t+2*p+1=t+1+2*p by omega,(m (t+1) (by omega)).1,
      z.2.2.2,z.2.2.1] at l
    rw [z.2.1]
    cases y : rail x o (t+2*p) (d-2) <;> cases a <;> cases b <;> simp [y] at l ⊢
  rw [k,z.2.1,(m t h).1,z.2.2.1] at g
  exact g

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
