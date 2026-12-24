import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortState

/-!
No two different loaded words merge at any common later tick.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x y y' : Row} {o z z' : Int} {T s t t' n N r : Nat}
  {b b' : Bool} {w w' : Tape}

theorem synchronous (h : Drifted x o T) (l : since x o T (n+1)≤s)
    (g : Follows y x z o t s T n) (f : Follows y' x z' o t' s T n) (u : Nat) :
    (∀i≤n,read y z t (t+u) i=read y' z' t' (t'+u) i) ↔
    (∀i≤n,read y z t t i=read y' z' t' t' i) := by
  obtain ⟨j,_,a⟩ := g
  obtain ⟨k,_,d⟩ := f
  have q (m : Nat) : (∀i≤n,read y z t (t+m) i=read y' z' t' (t'+m) i) ↔
      j%2^(n+1)=k%2^(n+1) := by
    rw [←Wire.align h (n:=n+1) (t:=s+m) (by omega)]
    constructor
    · intro v i e
      have r := v i (by omega)
      rw [a m _ (by omega),d m _ (by omega),show s+4*j+m=s+m+4*j by omega,
        show s+4*k+m=s+m+4*k by omega] at r
      exact r
    intro v i e
    rw [a m _ e,d m _ e,show s+4*j+m=s+m+4*j by omega,show s+4*k+m=s+m+4*k by omega]
    exact v i (by omega)
  exact (q u).trans (q 0).symm

theorem keep (h : Drifted x o T)
    (g : Contact y x z o t (visit x o T n N r w) T n b)
    (f : Contact y' x z' o t' (visit x o T n N r w') T n b') (u : Nat) :
    (∀i≤n,read y z t (t+u) i=read y' z' t' (t'+u) i) ↔
      (∀i<n,w i=w' i) ∧ b=b' := by
  have l : since x o T (n+1)≤warm x o T n N r := by unfold warm;omega
  rw [synchronous h l (track h g) (track h f)]
  have a := state h g
  have d := state h f
  constructor
  · intro r
    refine ⟨?_,?_⟩
    · intro i v
      rw [←a.1 i v,←d.1 i v,r i (by omega)]
    rw [←a.2,←d.2,r n (Nat.le_refl _)]
  rintro ⟨q,v⟩ i k
  rcases Nat.eq_or_lt_of_le k with rfl|e
  · rw [a.2,d.2,v]
  rw [a.1 i e,d.1 i e,q i e]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
