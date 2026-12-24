import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireEarlier

/-!
Paired ordinary visits carry contrasting values east from a lower tap. The XOR corrections accumulated along both crossings are equal.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open Write

def Passage (x : Row) (o : Int) (T n i s k j l : Nat) (b : Bool) :=
  let a : Int := ↑(address x o T i)
  let d : Int := ↑(address x o T n)
  let u := s+4*j
  let v := s+4*l
  Opposite (Table x o T (s+k) j) (Table x o T (s+k) l) n i ∧
  (∀m<i,Table x o T s j m=Table x o T s l m) ∧
  rail x o u a≠rail x o v a ∧
  mask x o u a k=mask x o v a k ∧
  (∃c,Gate x o d (u+k) c b ∧ Gate x o d (v+k) (!c) b) ∧
  Transmits x o u a k d ∧ Transmits x o v a k d

variable {x : Row} {o : Int} {T n i s k : Nat} {b : Bool}

theorem oppositeMask {a d : Int} {u v : Nat} {c : Bool}
    (g : rise a k=d-2) (f : rail x o u a≠rail x o v a)
    (p : Gate x o d (u+k) c b) (q : Gate x o d (v+k) (!c) b) :
    mask x o u a k=mask x o v a k := by
  apply sameMask f
  rw [←carry,←carry,g,p.2.1,q.2.1]
  cases c <;> decide

theorem paired (h : Drifted x o T) (u : since x o T n≤s) (a : i<n)
    (g : rise (address x o T i) k=↑(address x o T n)-2)
    (e : Input x o T n (s+k) i b) :
    ∃j<2^(n+1),∃l<2^(n+1),Passage x o T n i s k j l b := by
  obtain ⟨j,v,l,w,c,r,p,q⟩ := e
  have z := first h (Nat.le_trans u (Nat.le_add_right _ k)) u a r
  rw [show s+k+4*j=s+4*j+k by omega] at p
  rw [show s+k+4*l=s+4*l+k by omega] at q
  exact ⟨j,v,l,w,r,z.1,z.2,oppositeMask g z.2 p q,⟨c,p,q⟩,causal g p,causal g q⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire
