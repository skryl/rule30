import Rule30.WatchHeadCanalSquareFinite

/-! Every starting state, every tested position and both choices of
the deleted letters give the same final state at the chosen scales. -/
namespace Rule30.SparseTag.Square
open Rotor.Front.Pair.Compass.Ring.Peak.Color (Count)
open Octet (hole)

variable {S : Type} {op : S → Bool → S} {n : Nat} (h : Stable op (side n))
include h

theorem Stable.twice (w : Bits) :
    Same op (copies w (side n)++copies w (side n)) (copies w (side n)) := by
  rw [←join,←Nat.two_mul]
  exact h _ _ (by decide)

theorem Stable.dormant (z : Bool) : Same op (silent n z) (silent n false) := by
  cases z
  · exact Same.still _
  unfold silent pack
  rw [←List.append_assoc]
  exact ((h.twice _).cat (Same.still _)).via
    ((Same.still _).cat (h.twice _).swap)

theorem Stable.restore (z : Bool) : Same op (short n z) (full n) := by
  have e : Same op (copies (silent n z) (side n)++wall n) (wall n) :=
    (((h.dormant z).repeat _).cat (Same.still _)).via (h.twice _)
  exact (h _ 2 (by decide)).swap.cat e

theorem Stable.reduce (w : Bits) :
    Same op (copies w (4*area n)) (copies w (side n)) := by
  have := sidePos n
  rw [area,←Nat.mul_assoc]
  exact h _ _ (by omega)

theorem Stable.splice (z : Bool) : Same op (wall n++cut n z) (wall n++reserve n) := by
  rw [cut,←List.append_assoc]
  have b : Same op (wall n++copies (silent n z) (4*area n-side n)) (wall n) := by
    apply Same.via ((Same.still _).cat ((h.dormant z).repeat _))
    have := sideArea n
    rw [wall,←join,Nat.add_sub_of_le (by omega)]
    exact h.reduce _
  exact b.cat (h.reduce _).swap

theorem Stable.endOfGrid (z : Bool) :
    Same op (grid n (side n)++cut n z) (raised n) := by
  have p : grid n (side n)=grid n n++full n := by
    rw [grid,side,join];simp [grid,copies]
  rw [raised,p,List.append_assoc,List.append_assoc,full,List.append_assoc,List.append_assoc]
  exact (Same.still _).cat ((Same.still _).cat (h.splice _))

theorem Stable.everywhere (i : Nat) (z : Bool) (l : i≤n) :
    Same op (defect n i z) (intact n) := by
  have a : grid n (side n)=grid n i++(full n++grid n (n-i)) := by
    unfold grid
    rw [←show copies (full n) (n-i+1)=full n++copies (full n) (n-i) from rfl,←join,
      show i+(n-i+1)=side n by unfold side;omega]
  apply Same.cat _ (Same.still _)
  refine Same.via ?_ (h.endOfGrid z)
  rw [a,List.append_assoc,List.append_assoc,lowered]
  exact (Same.still _).cat ((h.restore z).cat (Same.still _))

omit h in
theorem collision (s : Count S) (step : S → Bool → S) (B m : Nat) (hm : 0<m) :
    ∃k,B≤k ∧ m∣side k ∧ ∀i≤k,∀z,Same step (defect k i z) (intact k) := by
  let d := multiple s.size*m*(s.size+B+1)
  have r : s.size+B+1≤d := Nat.le_mul_of_pos_left _ (Nat.mul_pos (positive _) hm)
  have f : side (d-1)=d := Nat.sub_add_cancel (by omega)
  have a : Stable step (side (d-1)) := by
    rw [f]
    exact stabilize s step d (by omega) (Nat.dvd_trans
      (Nat.dvd_mul_right (multiple s.size) m) (Nat.dvd_mul_right _ _))
  refine ⟨d-1,by omega,?_,fun i l z => a.everywhere i z l⟩
  rw [f]
  exact Nat.dvd_trans (Nat.dvd_mul_left _ (multiple s.size)) (Nat.dvd_mul_right _ _)

end Rule30.SparseTag.Square
