import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMix

/-!
One reset bounds the time to align all four instances of the offset-three register.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def lag (p : Nat) (u v : Bool) :=
  (if u then 4 else 0) + (if v then p else 0)

def synchrony (x y : Arm) (e t : Nat) :=
  x.a t=y.a (t+e) ∧ x.b t=y.b (t+e)

variable {x y : Arm} {X : Four} {p t : Nat}

theorem settle (a : Runs x) (b : Runs y) (c : Nor.Anti x.a 0 p)
    (e : Nat) (m : ∀t,x.a t=y.a (t+e)) (l : p+1≤t) :
    synchrony x y e t := by
  obtain ⟨s,u,g⟩ : ∃s,s≤p ∧ x.a s=true := by
    cases h : x.a 0 with
    | true => exact ⟨0,by omega,h⟩
    | false =>
      have w := c 0 (by omega)
      rw [Nat.zero_add,h] at w
      exact ⟨p,by omega,w⟩
  refine ⟨m t,?_⟩
  have z : s+1≤t := by omega
  clear l
  induction z with
  | refl =>
    rw [show s+1+e=s+e+1 by omega,a.1 _ (by omega),b.1 _ (by omega),←m,g]
    rfl
  | @step t _ ih =>
    rw [show t+1+e=t+e+1 by omega,a.1 _ (by omega),b.1 _ (by omega),m,ih]

theorem sync (h : Sources X p) (u v : Bool) (l : p+1≤t) :
    synchrony (X u v) (X false false) (lag p u v) t := by
  refine settle (h.1 u v) (h.1 false false) (h.2.1 u v) _ ?_ l
  intro s
  rw [h.2.2 u v s,lag,←Nat.add_assoc]
  cases v with
  | false => simp
  | true =>
    simp only [↓reduceIte,Bool.xor_true]
    rw [h.2.1 false false _ (by omega)]

def delta (x : Arm) (p t : Nat) := x.b t ^^ x.b (t+p)

theorem aligned (h : Sources X p) {s : Nat} (g : Linear X Arm.b s)
    (l : s+p+1≤t) :
    delta (X false false) p t=delta (X false false) p (t+4) := by
  have w := g t (by omega)
  rw [(sync h false true (show p+1≤t by omega)).2,
    (sync h true false (show p+1≤t by omega)).2,
    (sync h true true (show p+1≤t by omega)).2] at w
  simpa [delta,lag,Nat.add_assoc] using w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
