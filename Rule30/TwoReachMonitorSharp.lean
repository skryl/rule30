import Rule30.TwoReachMonitorDetector

/-!
The all-phase guard widths are sharp for one slot with arbitrary
right exterior. The second example starts with a legal eleven-cell
word. No claim of reachability of both exteriors from a specific
common serial initializer is needed or made here.
-/
namespace Rule30.Two.Reach.Monitor
open Feedback.Five Packet
private def edge (n : Nat) (b : Bool) : Row := fun i =>
  if i<0 then slot false (fun _ => false) i
  else if i=n then b else (26:Nat).testBit i.toNat

private theorem held (n : Nat) (h : 8≤n) (b : Bool) :
    Held (edge n b) (slot false (fun _ => false)) 2 := by
  refine ⟨fun _ l => if_pos l,?_⟩
  intro i hi
  rw [edge,if_neg (by omega),if_neg (by omega),Int.zero_add,show (i:Int).toNat=i by omega]
  rfl

private theorem before (n : Nat) (i : Int) (e : i<n) :
    edge n false i=edge n true i := by
  simp [edge,show i≠n by omega]

theorem sharp :
    ∃ x y z, Held x (slot false z) 2 ∧ Held y (slot false z) 2 ∧
      (∀ i : Int, i<8 → x i=y i) ∧ run x 2 6≠run y 2 6 :=
  ⟨_,_,_,held 8 (by decide) false,held 8 (by decide) true,before 8,by decide +kernel⟩

theorem wider_sharp :
    ∃ x y z, Held x (slot false z) 2 ∧ Held y (slot false z) 2 ∧
      Has x 0 11 (Wide.word true 2) ∧ Has y 0 11 (Wide.word true 2) ∧
      (∀ i : Int, i<11 → x i=y i) ∧ run x 2 9≠run y 2 9 := by
  have h (b : Bool) : Has (edge 11 b) 0 11 (Wide.word true 2) := by
    intro i hi
    rw [edge,if_neg (by omega),if_neg (by omega),Int.zero_add,show (i:Int).toNat=i by omega]
    rfl
  exact ⟨_,_,_,held 11 (by decide) false,held 11 (by decide) true,h _,h _,before 11,by decide +kernel⟩

end Rule30.Two.Reach.Monitor
