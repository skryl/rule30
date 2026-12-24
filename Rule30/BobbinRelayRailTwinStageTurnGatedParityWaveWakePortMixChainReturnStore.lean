import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnKey

/-!
Permanent storage and higher stations on the original forward orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- The newly written bit is sampled forever at a fixed offset and
cadence. All lower taps follow a common reference, and the family of
higher flip periods is unbounded. -/
def Stored (y x : Row) (z o : Int) (t U T n : Nat) (b : Bool) :=
  Contact y x z o t U T n b ∧
  (∀i≤n,address y z t i=address x o T i) ∧
  (∀i,Nor.Station y z t i) ∧
  (∀k,∀i<n,read y z t (t+k) i=read x o T (U+k) i) ∧
  ∀j,read y z t (t+(period n+period n)*j) n=b ∧
      read y z t (t+(period n+period n)*j+period n) n=(!b)

variable {x y : Row} {z o d : Int} {T U t n p : Nat} {b : Bool}

theorem recall (h : Toggle y z d t p) (g : rail y z t d=b) (j : Nat) :
    rail y z (t+(p+p)*j) d=b ∧ rail y z (t+(p+p)*j+p) d=(!b) := by
  have a : rail y z (t+(p+p)*j) d=b := by
    induction j with
    | zero => simpa using g
    | succ j ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc,(h _ (by omega)).1,
        (h _ (by omega)).1,ih,Bool.not_not]
  exact ⟨a,by rw [(h _ (by omega)).1,a]⟩

theorem store (h : Drifted x o T) (l : since x o T (n+1)≤U)
    (a : Contact y x z o t U T n b) : Stored y x z o t U T n b := by
  have e {i : Nat} (g : i≤n) := addresses h a.1 l a.2.1 g
  have v := free h l a.2.1
  refine ⟨a,fun _ g => e g,Nor.station a.1,?_,?_⟩
  · intro k i g
    rw [read,read,e (Nat.le_of_lt g)]
    exact stays a.2.1.1 k _ (by have w := strict h g;omega)
  intro j
  rw [read,read,e (Nat.le_refl _)]
  exact recall v a.2.2 j

theorem returned (h : Drifted x o T) (q : Landing x o T n U)
    (p : U%4=t%4) (a : block y z (address x o T n) t=home b) :
    Stored (restart y x z o (address x o T n) t U) x (z+3) o t U T n b := by
  have s := seat a q.2.2
  apply store h q.1
  have l := room h n
  exact ⟨inherited h (Nat.le_trans (bandTime _ _ _ _) q.1) p s.1 (by omega),
    join h (ready q.1 n (Nat.lt_succ_self _)) s.1,s.2⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
