import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeNorPrepare

/-!
The tied-input fallback admits all four raw pairs within a bounded time.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {a b c d e f : Tape} {T t p : Nat}

theorem pairStream (h : Anti a T (4*p)) (u : T≤t) :
    Anti (fun i => a (t+2*i)) 0 (2*p) := by
  intro i _
  dsimp only
  rw [show t+2*(i+2*p)=t+2*i+4*p by omega]
  exact h _ (by omega)

theorem shifted (g : Block a b c d e f T) (u : T≤t) (r : Charged a b c t)
    (k : Nat) :
    let s := t+2*k+4
    d s=a (t+2*(k+1)) ∧ e s=a (t+2*(k+1)) ∧ f s=a (t+2*k) := by
  obtain ⟨_,w,v⟩ := push g (r k).1 (by omega) (r k).2
  rw [show t+2*k+2=t+2*(k+1) by omega] at w v
  have b := push g (r (k+1)).1 (by omega) (r (k+1)).2
  have l := shift g (r (k+1)).1 (by omega) (r (k+1)).2 (w.trans v.symm)
  dsimp only
  rw [show t+2*k+4=t+2*(k+1)+2 by omega,b.2.1,b.2.2,l.2,v]
  exact ⟨rfl,rfl,rfl⟩

/-- Two adjacent symbols of the stream at the pair rate enter one
local neighbourhood. The left and center arguments agree. -/
theorem tied (h : Anti a T (4*p)) (g : Reset a b T) (w : Dry a b T)
    (v : Block a b c d e f T) (u : T≤t) (x y : Bool) :
    ∃r,t≤r ∧ r<t+3*(4*p)+7 ∧ d r=x ∧ e r=x ∧ f r=(!y) := by
  have z : 4*p=2*(2*p) := by omega
  have q := h
  rw [z] at q
  obtain ⟨s,k,l,m⟩ := prepare q g w v.1 u
  obtain ⟨j,_,o,A,B⟩ := both (pairStream h (show T≤s by omega)) (Nat.le_refl _) (!y) x
  obtain ⟨C,D,E⟩ := shifted v (by omega) m j
  exact ⟨s+2*j+4,by omega,by omega,C.trans B,D.trans B,E.trans A⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
