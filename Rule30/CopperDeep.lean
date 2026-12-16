import Rule30.CopperCross

/-! Move the sender boundary arbitrarily far below the currently
active tape. Its real contact then differs between the two head
choices at the same elapsed tick, despite the common suffix. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program)
open Queue (Panel launch limit)
open Queue.Tower.Sentry.Canal
open Repetition
open Ruler (frame)

variable (p : Program) (j k : Nat) (u : Word) (D : Nat) (b : Bool)

def raw := (Queue.panel p).P*D
def arrival := port ((Queue.panel p).tap k) (raw p D)
def deep := carrier p k ((Queue.panel p).P*launch j (b::u)+raw p D)
def trialRow := (deep p j k u D b).deck j (b::u)

theorem board :
    Coupler.Panel (run (trialRow p j k u D b) (raw p D)) (arrival p k D) := by
  let q := Queue.panel p
  let s := deep p j k u D b
  let t := q.P*launch j (b::u)
  let r := q.tap k
  have c : Coupler.Panel (run s.u (t+raw p D)) (port r (t+raw p D)) :=
    (fit _ _ _).1
  change Coupler.Panel (run (frame s.u t) (raw p D)) _
  refine ⟨?_,?_⟩
  · intro i
    rw [←physical,show arrival p k D-↑i+↑t=port r (t+raw p D)-↑i by
      unfold arrival port r q;omega]
    exact c.1 i
  intro i a
  rw [←physical,show arrival p k D+1+↑i+↑t=port r (t+raw p D)+1+↑i by
    unfold arrival port r q;omega]
  exact c.2 i a

def Retains (q : Panel) (k : Nat) (x y : Row) :=
  ∀ t i, q.tap k≤i → frame x t i=frame y t i

theorem retained : Retains (Queue.panel p) k (trialRow p j k u D b)
    ((Queue.panel p).deck j (b::u)) := by
  intro t
  apply Ruler.same
  intro i h
  let s := deep p j k u D b
  have e := s.preserved (launch j (b::u)) i h
  rw [show s.E=0 from rfl,Nat.zero_add] at e
  exact e

def Contact :=
  let s := deep p j k u D b
  let x := trialRow p j k u D b
  let q := Queue.panel p
  let d := arrival p k D
  s.Enabled p ∧
    Retains q k x (q.deck j (b::u)) ∧
    Coupler.Panel (run x (raw p D)) d ∧ run x (raw p D) (d+31)=(!b) ∧
    (∀ n, raw p D<n → (Failed (run x) (d-41*↑n) ↔ b=true))

theorem bridge (a : j<k) (U : Nat) :
    ∃ w<2^(k+1), ∀ b, Contact p j k u (U+w) b := by
  let q := Queue.panel p
  obtain ⟨w,h,f⟩ := choose q j k U u a
  refine ⟨w,h,fun b => ?_⟩
  let D := U+w
  let d := arrival p k D
  let x := trialRow p j k u D b
  have r := retained p j k u D b
  have g := board p j k u D b
  have v : run x (raw p D) (d+31)=(!b) := by
    rw [show d+31=q.tap k+↑(raw p D) by unfold d arrival port q;omega]
    exact (r (raw p D) _ (Int.le_refl _)).trans (f b)
  refine ⟨⟨rfl,rfl⟩,r,g,v,fun n e => ?_⟩
  exact (inTime g (clean g.1 e)).trans (by rw [v];simp)

end Rule30.Copper
