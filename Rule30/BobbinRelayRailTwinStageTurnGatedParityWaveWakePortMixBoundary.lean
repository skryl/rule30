import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixSync

/-!
A repeated sensitivity at period four would force a common pair of low boundaries.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Arm} {X : Four} {p s t : Nat}

theorem quiet (r : Runs x) (h : Nor.Anti x.a 0 (2*p)) (u : Nat) :
    ∃s,u≤s ∧ delta x (2*p) s=false := by
  obtain ⟨t,l,_,a,b⟩ := Nor.both h (Nat.zero_le u) false false
  cases e : x.b (t+1) with
  | false =>
    refine ⟨t+1,by omega,?_⟩
    rw [delta,e,show t+1+2*p=t+2*p+1 by omega,r.1 _ (by omega),h _ (by omega),a]
    rfl
  | true =>
    refine ⟨t+2,by omega,?_⟩
    rw [delta,show t+2=t+1+1 by omega,show t+1+1+2*p=t+1+2*p+1 by omega,
       r.1 (t+1) (by omega),r.1 (t+1+2*p) (by omega),h _ (by omega),b,e]
    rfl

theorem reset (r : Runs x) (h : Nor.Anti x.a 0 p) (u : 1≤t)
    (l : delta x p t=false) : Nor.Anchor x.b p t := by
  obtain ⟨s,rfl⟩ : ∃s,t=s+1 := ⟨t-1,by omega⟩
  rw [delta,show s+1+p=s+p+1 by omega,
    r.1 _ (by omega),r.1 _ (by omega),h _ (by omega)] at l
  rw [Nor.Anchor,show s+1+p=s+p+1 by omega,
    r.1 _ (by omega),r.1 _ (by omega),h _ (by omega)]
  cases a : x.a s <;> cases b : x.b s <;> cases c : x.b (s+p) <;> simp [a,b,c] at l ⊢

theorem phase (h : Sources X p) (g : Linear X Arm.b s) (l : s+p+1≤t)
    (k : Nat) : delta (X false false) p (t+4*k)=delta (X false false) p t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,←aligned h g (show s+p+1≤t+4*k by omega)]
    exact ih

theorem every (h : Sources X (8*p)) (g : Linear X Arm.b s)
    (l : s+8*p+1≤t) (u v : Bool) (k : Nat) :
    delta (X u v) (8*p) (t+4*k)=delta (X false false) (8*p) t := by
  have a := (sync h u v (show 8*p+1≤t+4*k by omega)).2
  have b := (sync h u v (show 8*p+1≤t+4*k+8*p by omega)).2
  have z : ∃r,t+4*k+lag (8*p) u v=t+4*r := by
    cases u <;> cases v <;> simp only [lag,Bool.false_eq_true,↓reduceIte]
    · exact ⟨k,by omega⟩
    · exact ⟨k+2*p,by omega⟩
    · exact ⟨k+1,by omega⟩
    exact ⟨k+1+2*p,by omega⟩
  obtain ⟨r,w⟩ := z
  rw [←phase h g l r,delta,delta,a,b,w,show t+4*k+8*p+lag (8*p) u v=t+4*r+8*p by omega]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
