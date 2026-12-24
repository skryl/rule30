import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteVisit

/-!
A one-coordinate change in the complete lower word sometimes reverses an actual CNOT control. Either old value at the target can be requested for the two observations.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def line (x : Row) (o : Int) (T n t : Nat) :=
  samples x o (address x o T n) t

def Input (x : Row) (o : Int) (T n t i : Nat) (b : Bool) :=
  ∃j<2^(n+1),∃k<2^(n+1),∃a,
    Opposite (Table x o T t j) (Table x o T t k) n i ∧
    Gate x o (address x o T n) (t+4*j) a b ∧
    Gate x o (address x o T n) (t+4*k) (!a) b

variable {x : Row} {o : Int} {T t n : Nat}

theorem place (h : Drifted x o T) (l : readyAt x o T n≤t)
    (k : Nat) (e : k<2^n) (b : Bool) :
    ∃j<2^(n+1), (∀i<n,Table x o T t j i=Table x o T t k i) ∧
      Gate x o (address x o T n) (t+4*j) (line x o T n t k) b := by
  obtain ⟨s,w,y,z⟩ := visit h (n:=n) (t:=t+4*k) (by omega) b
  rw [Nat.pow_succ]
  rcases w with w|w
  · subst s
    exact ⟨k,by omega,fun _ _ => rfl,z⟩
  rw [interval, Nat.add_assoc,←Nat.mul_add] at w
  subst s
  exact ⟨k+2^n,by omega,y,z⟩

theorem access (h : Drifted x o T) (l : since x o T n≤t) (a : readyAt x o T n≤t)
    (e : parity (line x o T n t) (2^n)=true)
    (i : Nat) (v : i<n) (b : Bool) : Input x o T n t i b := by
  obtain ⟨f,g,y⟩ := pairings h l i v
  obtain ⟨k,u,d⟩ := sensitive g e
  obtain ⟨j₀,l₀,w₀,z₀⟩ := place h a (f k) (g k u).1 b
  obtain ⟨j₁,l₁,w₁,z₁⟩ := place h a k u b
  refine ⟨j₀,l₀,j₁,l₁,_,?_,z₀,?_⟩
  · intro r b
    rw [w₀ r b,(y k) r b]
    by_cases p : r=i
    · rw [flip,if_pos p,flip,if_pos p,w₁ r b]
    rw [flip,if_neg p,flip,if_neg p,w₁ r b]
  have m : line x o T n t k=(!line x o T n t (f k)) := by
    cases p : line x o T n t k <;> cases q : line x o T n t (f k) <;>
      simp [p,q] at d ⊢
  rw [←m]
  exact z₁

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
