import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeNorBlock

/-!
A bounded synchronization interval supplies a permanent pair phase.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- At each subsequent pair boundary the fourth offset is high. -/
def Charged (a b c : Tape) (t : Nat) :=
  ∀k,Pair a b (t+2*k) ∧ c (t+2*k)=true

variable {a b c : Tape} {T t p : Nat}

theorem charge (r : ∀k,Pair a b (t+2*k)) (h : Cells a b c T)
    (u : T≤t) (w : c t=true) : Charged a b c t := by
  intro k
  refine ⟨r k,?_⟩
  induction k with
  | zero => exact w
  | succ k ih =>
    rw [show t+2*(k+1)=t+2*k+2 by omega,charging h (r k) (by omega),
      ih,Bool.or_true]

theorem prepare (h : Anti a T (2*p)) (g : Reset a b T) (w : Dry a b T)
    (v : Cells a b c T) (u : T≤t) :
    ∃r,t≤r ∧ r≤t+2*p+3 ∧ Charged a b c r := by
  obtain ⟨s,k,y,m⟩ : ∃s,t≤s ∧ s≤t+1 ∧ Anchor b (2*p) s := by
    rcases resetPair h g w u with e|e
    · exact ⟨t,by omega,by omega,e⟩
    exact ⟨t+1,by omega,by omega,e⟩
  have j := paired h g w (show T≤s by omega) m
  obtain ⟨q,z,l⟩ : ∃q,q≤p ∧ a (s+2*q)=false := by
    cases e : a s with
    | false => exact ⟨0,by omega,e⟩
    | true => exact ⟨p,by omega,by rw [h _ (by omega),e];rfl⟩
  refine ⟨s+2*q+2,by omega,by omega,charge ?_ v (by omega) ?_⟩
  · intro i
    rw [show s+2*q+2+2*i=s+2*(q+1+i) by omega]
    exact j _
  rw [charging v (j q) (by omega),l]
  rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
