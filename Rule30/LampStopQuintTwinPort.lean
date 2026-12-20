import Rule30.LampStopQuintTwinCards

/-!
Only two cells are needed to choose among the four input cases.
This statement covers the complete row. The continuation below
the eventual stored pair can be arbitrary.
-/
namespace Rule30.LampStop.Quint.Twin
open HiddenTile.Relay (put)
open HiddenTile.Restart (rewind under)
open HiddenTile.Birch (sameRewind)
set_option Elab.async false
set_option maxHeartbeats 2000000

def rear (j : Int) (b o : Bool) (y : Row) :=
  plant j (last b o) (face (j-4) (state b o) y)
def mid (j : Int) (b o : Bool) (y : Row) :=
  plant j (middle b o) (rear (j-4) b o y)
def pre (j : Int) (b o : Bool) (y : Row) :=
  plant j (first b o) (mid (j-4) b o y)
def setup (j : Int) (b o : Bool) (y : Row) :=
  plant j (initial (branch b)) (pre (j-4) b o y)

def stock (j : Int) (o : Bool) (y : Row) :=
  put (setup j false false y) (j-14) o
def mount (j : Int) (b o : Bool) (y : Row) :=
  face j (branch b) (stock j o y)

variable {x y : Row} {j : Int} {b o : Bool}

private theorem rear_same (j : Int) (b o : Bool) (y : Row) (i : Int) (l : i<j-13) :
    rear j false false y i=rear j b o y i := by
  rw [rear,rear]
  apply last_link b o j _ _ (face_sites _ _ _) (face_sites _ _ _) _ _ l
  intro k e
  rw [face,face,if_pos e,if_pos e]

theorem mid_same (j : Int) (b o : Bool) (y : Row) (i : Int) (l : i<j-13) :
    mid j false false y i=mid j b o y i := by
  rw [mid,mid]
  exact later_link b o j _ _ (sites (fun _ _ => rfl)) (sites (fun _ _ => rfl))
    (rear_same _ _ _ _) i l

private theorem pre_same (j : Int) (b o : Bool) (y : Row) (i : Int) (l : i<j-13) :
    pre j false false y i=pre j b o y i := by
  rw [pre,pre]
  exact next_link b o j _ _ (sites (fun _ _ => rfl)) (sites (fun _ _ => rfl))
    (mid_same _ _ _ _) i l

theorem same (j : Int) (b o : Bool) (y : Row) (i : Int) (l : i<j-14) :
    setup j false false y i=setup j b o y i := by
  rw [setup,setup]
  apply Eq.trans (b:=plant j (initial (branch b)) (pre (j-4) b false y) i)
  · exact first_link b j _ _ (sites (fun _ _ => rfl)) (sites (fun _ _ => rfl))
      (pre_same _ _ _ _) _ (by omega)
  exact Binary.shared (close b o) (sites (fun _ _ => rfl)) (sites (fun _ _ => rfl))
    (fun k h => (pre_same (j-4) b false y k h).symm.trans (pre_same _ _ _ _ _ h)) i l

theorem pin (j : Int) (b o : Bool) (y : Row) : setup j b o y (j-14)=o := by
  have z : HiddenTile.Strip (pre (j-4) b o y) (j-4-13) 14 (first b o).bits :=
    sites (fun _ _ => rfl)
  rw [setup,plant,if_pos (by omega),under,show (j-3-↑(10:Nat)-(j-14)-1).toNat=0 by omega,
    sameRewind (v:=Bridge.raw (first b o)) _ _ _ _
      (fun i h => Bridge.matchesRaw (j:=j) z i (by omega))]
  cases b <;> cases o <;> decide +kernel

theorem plain (h : Fits x j (mount j b o y)) : Fits x j (setup j b o y) := by
  intro i l
  rw [h _ l,mount,face]
  split
  · rename_i q
    rw [stock,put]
    split
    · rename_i e
      rw [e,pin]
    exact same _ _ _ _ _ (by omega)
  · rename_i q
    rw [setup,plant,if_neg q,if_pos l]

theorem inputs (h : Fits x j (mount j b o y)) : x (j-4)=b ∧ x (j-14)=o := by
  refine ⟨?_,(plain h _ (by omega)).trans (pin j b o y)⟩
  rw [h _ (by omega),mount,face,if_neg (by omega),if_pos (by omega),
    show (j-4-(j-13)).toNat=9 by omega]
  cases b <;> rfl

theorem write (j : Int) (b o r e : Bool) (y : Row) :
    put (put (mount j b o y) (j-14) e) (j-4) r=mount j r e y := by
  funext i
  rw [put,put,mount,mount,face,face]
  by_cases z : i<j-13
  · rw [if_neg (by omega),if_pos z,if_pos z,stock,stock,put,put]
    split <;> rfl
  rw [if_neg (show i≠j-14 by omega),if_neg z,if_neg z]
  by_cases l : i≤j
  · rw [if_pos l,if_pos l]
    have q : ∀b r, ∀n : Fin 14,
        (if n.val=9 then r else (initial (branch b)).bits.testBit n.val)=
          (initial (branch r)).bits.testBit n.val := by decide +kernel
    simp only [show (i=j-4)=((i-(j-13)).toNat=9) by apply propext;omega]
    exact q b r ⟨(i-(j-13)).toNat,by omega⟩
  rw [if_neg (by omega),if_neg l,if_neg l]

end Rule30.LampStop.Quint.Twin
