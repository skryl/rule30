import Rule30.TrackLyricWestProbeForkCM

/-! Infinitely many pairs with the same survey result and opposite
final verdicts. They also present opposite generated heads to the
same rolling controls after a complete replacement of the window. -/
namespace Rule30.TrackLyric.West.Probe.Roll
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Rapid.Code (tape)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1800

theorem nearby (c : Nat) (h : 0<c) :
    (11*c).log2=(13*c).log2 ∨ (143*c).log2=(169*c).log2 := by
  by_cases e : (11*c).log2=(13*c).log2
  · exact .inl e
  right
  have m := (Nat.le_log2 (show 11*c≠0 by omega)).mp (Nat.le_refl _)
  have n := (Nat.le_log2 (show 13*c≠0 by omega)).mpr
    (Nat.le_trans m (show 11*c≤13*c by omega))
  let r := (11*c).log2+1
  have l : 11*c<2^r := Nat.lt_log2_self
  have u : 2^r≤13*c := (Nat.le_log2 (by omega)).mp (by unfold r;omega)
  have inRange (v : Nat) (a : 143*c≤v) (b : v≤169*c) : v.log2=r+3 := by
    have p : v≠0 := by omega
    have d : r+3≤v.log2 := by
      apply (Nat.le_log2 p).mpr
      rw [Nat.pow_add,show (2:Nat)^3=8 by rfl]
      omega
    have g : v.log2<r+4 := by
      apply (Nat.log2_lt p).mpr
      rw [Nat.pow_add,show (2:Nat)^4=16 by rfl]
      omega
    omega
  exact (inRange _ (Nat.le_refl _) (by omega)).trans
    (inRange _ (by omega) (Nat.le_refl _)).symm

theorem matched (b : Two.CM.Table) (y : Nat) :
    ∃j,y≤j ∧ j≤y+1 ∧ contrary Fixed.source (tape b 1 j) (tape b 0 (j+1)) := by
  let c := 7^Universal.data (Two.CM.program b)*13^y
  have p : 0<c := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have g (z : Nat) : Half.amount b 1 z=11*(7^Universal.data (Two.CM.program b)*13^z) ∧
      Half.amount b 0 (z+1)=13*(7^Universal.data (Two.CM.program b)*13^z) := by
    rw [Half.formula,Half.formula,Nat.pow_one,Nat.pow_zero,Nat.mul_one,Nat.pow_succ']
    constructor <;> ac_rfl
  obtain ⟨j,l,u,h⟩ : ∃j,y≤j ∧ j≤y+1 ∧ Half.rank b 1 j=Half.rank b 0 (j+1) := by
    rcases nearby c p with e|e
    · refine ⟨y,by omega,by omega,?_⟩
      rw [Half.rank,Half.rank,(g _).1,(g _).2]
      exact e
    refine ⟨y+1,by omega,by omega,?_⟩
    rw [Half.rank,Half.rank,(g _).1,(g _).2,Nat.pow_succ',
      Nat.mul_left_comm _ 13 (13^y),←Nat.mul_assoc 11,←Nat.mul_assoc 13]
    exact e
  refine ⟨j,l,u,?_⟩
  have eq := Rapid.Code.length b h
  obtain ⟨w,m⟩ := starts b 1 j
  obtain ⟨v,n⟩ := starts b 0 (j+1)
  rw [m,n] at eq ⊢
  rw [Weave.length,Weave.length,List.length_cons,List.length_cons] at eq
  apply fork Fixed.P (by omega)
  intro a
  rw [a] at m
  exact Nat.one_ne_zero (Rapid.Code.remove b (m.trans n.symm))

theorem opposite (y : Nat) :
    let b := Two.CM.example3
    ∃j,y≤j ∧ j≤y+1 ∧ contrary Fixed.source (tape b 1 j) (tape b 0 (j+1)) ∧
      accepts Fixed.source (Fixed.encoding.row (tape b 1 j)) ∧
      ¬accepts Fixed.source (Fixed.encoding.row (tape b 0 (j+1))) := by
  obtain ⟨j,l,u,h⟩ := matched Two.CM.example3 y
  exact ⟨j,l,u,h,(fixed _ _).mpr ((Two.CM.example3_result 1 j).mpr (by decide)),
    fun e => Nat.lt_irrefl 0 ((Two.CM.example3_result 0 (j+1)).mp ((fixed _ _).mp e))⟩

end Rule30.TrackLyric.West.Probe.Roll
