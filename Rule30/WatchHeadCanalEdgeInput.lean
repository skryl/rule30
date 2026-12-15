import Rule30.WatchHeadCanalEdgeTap

/-! Every selected address uses the same exterior periods.
On a pair of inputs the entire patch differs in one bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Edge
open Compass.Pulse (Word)

structure Slot where
  a : Address
  u : Nat

def Slot.width (s : Slot) := (s.a.first s.u+3-s.a.bottom s.u).toNat
def Slot.board (s : Slot) (b : Bool) := s.a.row (2*s.u) b
def Slot.clock (s : Slot) (b : Bool) (w : Word) := s.a.sender s.u b (launch 0 w)

def code (select : Word → Slot) (pick : Word → Bool) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := (select w).a.bottom (select w).u+1
  data w := List.ofFn fun i : Fin (select w).width =>
    (select w).board (pick w) ((select w).a.bottom (select w).u+1+↑i.val)

theorem placed (select : Word → Slot) (pick : Word → Bool) (w : Word) :
    (code select pick).row w=(select w).board (pick w) := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  let s := select w
  by_cases h : i≤s.a.bottom s.u
  · rw [if_pos (by change i<s.a.bottom s.u+1;omega),wall_read]
    change ground 0 (s.a.bottom s.u+1-i-1).toNat=s.board (pick w) i
    have p := s.a.bottomRow s.u (pick w) (s.a.bottom s.u+1-i-1).toNat
    rw [show s.a.bottom s.u-↑(s.a.bottom s.u+1-i-1).toNat=i by omega] at p
    exact p.symm
  rw [if_neg (by change ¬i<s.a.bottom s.u+1;omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show (select w).a.bottom (select w).u+1+
      ↑(i-((select w).a.bottom (select w).u+1)).toNat=i by unfold s at h;omega]
  rename_i a
  simp only [List.length_ofFn] at a
  change ¬(i-(s.a.bottom s.u+1)).toNat<s.width at a
  unfold Slot.width at a
  have q : s.board (pick w) i=false := by
    obtain ⟨j,rfl⟩ : ∃ j : Nat, i=s.a.first s.u+↑j := ⟨(i-s.a.first s.u).toNat,by omega⟩
    rw [Slot.board,s.a.top]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show crown s.a.phase<2^4 by unfold crown;split <;> decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [show (select w).board (pick w) i=false from q]
  simp [Period.read]

theorem Slot.singleton (s : Slot) :
    s.board true=flip (s.board false) (-↑(2*s.u:Nat)) := rfl

theorem Slot.contact (s : Slot) (b : Bool) (w : Word) :
    let x := s.clock b w
    x.tap s.a.j+↑(x.P*s.u)=0 ∧ x.row s.u (x.tap s.a.j)=(!b) ∧
    (∀ t<x.P*s.u, ¬detector.fires (run x.x t)) ∧
    (detector.fires (run x.x (x.P*s.u)) ↔ b=true) ∧
    (detector.eventually x.x ↔ b=true) :=
  ⟨(s.a.activeTap _ _ _).1,(s.a.activeTap _ _ _).2,s.a.early _ _,s.a.trigger _ _,s.a.decides _ _⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Edge
