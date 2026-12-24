import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepGateAdmit

/-!
Local reply sensitivity without any guide, and explicit finite end detection with the independent guide.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Changing the menu changes the actual response cell iff the debit
reaches zero and the two selected commands give different replies.
All menus use the very same detector dates and sites. -/
theorem sensitive {n i j : Nat} (f : i<2^n) (g : j<2^n) (h : Rear.cost j≤i)
    (k : Nat) (c : Bool) :
    let p := j != 0
    let t := endAt (charge n k i j)
    let load (m : Menu) := row n k i j c (words m)
    ∃q,(∀m,Selected (load m) t q p c) ∧
      ∀a b : Menu,∀s<k,(reply (load a) t q p s≠reply (load b) t q p s ↔
        i-Rear.cost j=0 ∧ value (a p s)≠value (b p s)) := by
  obtain ⟨q,_,_,u⟩ := machine f g h k c
  refine ⟨q,fun m => (u m).1,?_⟩
  intro a b s e
  by_cases z : i-Rear.cost j=0
  · rw [((u a).2.1 z s e).2.2.2,((u b).2.1 z s e).2.2.2]
    exact ⟨fun t => ⟨z,t⟩,fun t => t.2⟩
  rw [((u a).2.2 z s e).2.2,((u b).2.2 z s e).2.2]
  simp [z]

def Stop (x : Row) (t q : Nat) (p : Bool) (s : Nat) :=
  Admit x t q ∧ (∀u<s,pick x t q p u 2=false) ∧ pick x t q p s 2=true

def Final (m : Menu) (p : Bool) (s : Nat) :=
  (∀u<s,(m p u).isNone=false) ∧ (m p s).isNone=true

/-- The first explicit end symbol, when present within the finite menu,
has an exact detector in the admitted branch, including all earlier
slots and rejection on a miss. -/
theorem stop {n i j : Nat} (f : i<2^n) (g : j<2^n) (h : Rear.cost j≤i)
    (k : Nat) (c : Bool) :
    let p := j != 0
    let t := endAt (charge n k i j)
    ∃q,∀m : Menu,
      let x := row n k i j c (words m)
      Selected x t q p c ∧ ∀s<k,(Stop x t q p s ↔ i-Rear.cost j=0 ∧ Final m p s) := by
  obtain ⟨q,w⟩ := conditional f g h k c
  refine ⟨q,?_⟩
  intro m
  obtain ⟨u,v,b,_⟩ := w m
  refine ⟨u,?_⟩
  intro s l
  constructor
  · rintro ⟨a,y,z⟩
    refine ⟨v.mp a,fun t e => ?_,?_⟩
    · exact (b a t (by omega)).2.1.symm.trans (y t e)
    exact (b a s l).2.1.symm.trans z
  rintro ⟨a,y,z⟩
  have d := v.mpr a
  exact ⟨d,fun t e => (b d t (by omega)).2.1.trans (y t e),(b d s l).2.1.trans z⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
