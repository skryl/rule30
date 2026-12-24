import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortContact

/-!
Every loaded value follows a phase of the same physical register indefinitely.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x y : Row} {o z : Int} {T s t n N r : Nat} {b : Bool} {w : Tape}

theorem state (h : Drifted x o T)
    (g : Contact y x z o t (visit x o T n N r w) T n b) :
    (∀i<n,read y z t t i=w i) ∧ read y z t t n=b := by
  have l := (current x o T n N r w).1
  refine ⟨?_,?_⟩
  · intro i u
    rw [←word h n N r w i u,read,addresses h g.1 l g.2.1 (by omega : i≤n)]
    exact inputs h g.2.1 i u
  rw [read,addresses h g.1 l g.2.1 (Nat.le_refl _)]
  exact g.2.2

theorem first (h : Drifted x o T) (l : since x o T (n+1)≤s)
    (g : Contact y x z o t s T n b) :
    Write.Gate y z (address x o T n) t (Write.control x o (address x o T n) s) b ∧
    read y z t (t+1) n=(Write.control x o (address x o T n) s ^^ b) := by
  have q := gate h (ready l n (by omega)) g.2.1
  rw [g.2.2] at q
  refine ⟨q,?_⟩
  rw [read,addresses h g.1 l g.2.1 (Nat.le_refl _)]
  exact q.2.2.2

/-- The phase code is a proof witness only. The initial row uses the
word and the arithmetic arguments on opposite sides of the join. -/
def Follows (y x : Row) (z o : Int) (t s T n : Nat) :=
  ∃j<2^(n+1),∀u,∀i≤n,read y z t (t+u) i=read x o T (s+4*j+u) i

theorem track (h : Drifted x o T)
    (g : Contact y x z o t (visit x o T n N r w) T n b) :
    Follows y x z o t (warm x o T n N r) T n := by
  obtain ⟨e,v,a⟩ := replay h g.1 (current x o T n N r w).1 g.2.1
  let k := index x o T (warm x o T n N r) w n
  have u : k<2^n := index_lt _ _ _ _ _ _
  rw [show visit x o T n N r w=warm x o T n N r+4*k from rfl] at a
  unfold Follows
  rw [Nat.pow_succ]
  rcases v with rfl|rfl
  · exact ⟨k,by omega,a⟩
  rw [interval,show warm x o T n N r+4*k+4*2^n=warm x o T n N r+4*(k+2^n) by omega] at a
  exact ⟨k+2^n,by omega,a⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
