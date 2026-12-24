import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortLayout

/-!
A free incoming bit selects the actual phase of the new highest tap.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x y : Row} {o z : Int} {T s t n : Nat}

/-- The entire prefix has joined one of two genuine phases. -/
def Joined (y x : Row) (z o : Int) (t s T n : Nat) :=
  let d := address x o T n
  Agrees y x z o t s (↑d-1) ∧
  ∃e,(e=0 ∨ e=period n) ∧
    ∀u,Agrees y x z o (t+u) (s+e+u) d

theorem join (h : Drifted x o T) (l : readyAt x o T n≤s)
    (g : Agrees y x z o t s (↑(address x o T n)-1)) :
    Joined y x z o t s T n := by
  let d := address x o T n
  refine ⟨g,?_⟩
  by_cases e : rail y z t d=rail x o s d
  · refine ⟨0,Or.inl rfl,stays ?_⟩
    intro a v
    by_cases m : a=↑d
    · rw [m];exact e
    exact g _ (by unfold d at m;omega)
  refine ⟨period n,Or.inr rfl,stays ?_⟩
  intro a v
  by_cases m : a=↑d
  · rw [m,((taps h n).2.2.2 s l).1]
    cases A : rail y z t d <;> cases B : rail x o s d <;> simp [A,B] at e ⊢
  rw [Wire.Bus.westward h l a (by unfold d at m;omega)]
  exact g _ (by unfold d at m;omega)

theorem inputs (h : Drifted x o T) (g : Joined y x z o t s T n) :
    ∀i<n,rail y z t (address x o T i)=read x o T s i := by
  intro i b
  have w := strict h b
  exact g.1 _ (by omega)

theorem gate (h : Drifted x o T) (l : readyAt x o T n≤s)
    (g : Joined y x z o t s T n) :
    Write.Gate y z (address x o T n) t (Write.control x o (address x o T n) s)
      (rail y z t (address x o T n)) := by
  have w := g.1 (↑(address x o T n)-1) (Int.le_refl _)
  have q := Write.actual (w.trans ((taps h n).2.2.2 s l).2)
  rw [g.1 (↑(address x o T n)-2) (by omega)] at q
  exact q

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
