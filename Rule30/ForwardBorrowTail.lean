import Rule30.ForwardBorrowInputs

/-!
Every finite list has the same continuation. The default emitted
packet depends on the preceding 84 bits. Two equal windows therefore
give a period, with an effective finite search bound.
-/
namespace Rule30.Twin.Dual.Borrow
open RingScan
open Storage (Script defaults)

def wallpaper := stream defaults

theorem same_end (p : Script) (n : Nat) (a : ∀ j≥n,p j=Storage.blank) (k : Nat) (h : 84*n≤k) :
    stream p k=wallpaper k := by
  induction n generalizing p k with
  | zero =>
    have t : p=defaults := funext (fun j => a j (Nat.zero_le _))
    rw [t];rfl
  | succ n ih =>
    rw [show k=76+(k-76) by omega,wallpaper,rest,rest]
    exact prepare_local (fun j _ _ =>
      ih (Storage.tail p) (fun r t => a (r+1) (by omega)) j (by omega))

theorem Ready.aligned {x : Tape} {i : Nat} {s : Bool} {p : Script}
    (b : Ready x p i s) {n : Nat} (a : ∀ j≥n,p j=Storage.blank) (k : Nat) (u : 84*n≤k) :
    x (base i+k)=wallpaper k :=
  (congrFun b.supplies k).trans (same_end (Storage.shift p i) n
    (fun j v => a (i+j) (by omega)) k u)

theorem recurrence (j : Nat) : wallpaper (76+j)=prepare wallpaper j := rest defaults _

private def packed (x : Tape) (j n : Nat) :=
  (BitVec.ofBoolListLE (List.ofFn (fun k : Fin n => x (j+k.val)))).toNat

private theorem bounded (x : Tape) (j n : Nat) : packed x j n<2^n := by
  unfold packed
  simpa using (BitVec.ofBoolListLE (List.ofFn (fun k : Fin n => x (j+k.val)))).isLt

private theorem unpacked (x : Tape) (j n k : Nat) (u : k<n) :
    (packed x j n).testBit k=x (j+k) := by
  change (BitVec.ofBoolListLE (List.ofFn (fun k : Fin n => x (j+k.val)))).getLsbD k=_
  rw [BitVec.getLsb_ofBoolListLE]
  simp [List.getD,u]

theorem repeating : ∃ b r,0<r ∧ b+r≤2^84 ∧ Repeats wallpaper b r := by
  obtain ⟨b,t,l,u,e⟩ := Cascade.duplicate (2^84)
    (fun j => packed wallpaper j 84) (fun _ => bounded _ _ _)
  refine ⟨b,t-b,by omega,by omega,?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro h
    by_cases q : i<b+84
    · have v := congrArg (fun n : Nat => n.testBit (i-b)) e
      dsimp only at v
      rw [unpacked _ _ _ _ (by omega),unpacked _ _ _ _ (by omega),
        show b+(i-b)=i by omega,show t+(i-b)=i+(t-b) by omega] at v
      exact v.symm
    rw [show i+(t-b)=76+(i-76+(t-b)) by omega,recurrence,
      show i=76+(i-76) by omega,recurrence,Nat.add_sub_cancel_left]
    apply Loop.back_shift _ (by omega)
    intro j _ _
    apply Loop.back_shift _ (by omega)
    intro l _ _
    apply Loop.back_shift _ (by omega)
    intro m _ _
    apply Loop.back_shift _ (by omega)
    exact fun k _ _ => ih k (by omega) (by omega)

end Rule30.Twin.Dual.Borrow
