import Rule30.MiniStock

/-!
The finite witness and the infinite diagonal construction yield
the same row. A common 46-site head and the half-row return suffice
by left permutivity.
-/
namespace Rule30.Diagonal.Packets.Mini
open Ground (right EqualTo)
open Packet Plan.Packed
open Sections (Same)

def base := row [] true

private def readHead (i : Nat) : Digit :=
  ((evolve headBits i).testBit (40-2*i),(evolve headBits i).testBit (41-2*i))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem check : ∀ i : Fin 21, readHead i = grow 2 i := by
  decide +kernel

private theorem head_read : Same 21 (readAt setup (-2)) fuel := by
  intro i hi
  have h := setup_head.after i (m:=42-2*i) (by omega)
  have a := h (40-2*i) (by omega)
  have b := h (41-2*i) (by omega)
  rw [show -43+(i:Int)+↑(40-2*i:Nat) = -2-i-1 by omega] at a
  rw [show -43+(i:Int)+↑(41-2*i:Nat) = -2-i by omega] at b
  rw [← enough 2 i (by omega),← check ⟨i,hi⟩]
  change _ = readHead i
  rw [readAt,readHead,a,b]

theorem same_cells {u v : Row} {j : Int} {n : Nat}
    (h : Same n (readAt u j) (readAt v j)) (i : Int) (lo : j-2*n<i) (hi : i≤j) :
    u i = v i := by
  let k := (j-i).toNat/2
  have a (m : Nat) (lt : m<n) : Same (n-m) (recover (readAt u j) m) (recover (readAt v j) m) := by
    induction m with
    | zero => exact h
    | succ m ih =>
      intro l hl
      have f := (ih (by omega)).decode .reflect (1+l) (by omega)
      rw [Nat.add_comm 1] at f
      rw [recover,recover,inward,inward,Sections.drop,Sections.drop,Nat.add_comm 1,undo,undo]
      exact f
  have p : k<n := by unfold k;omega
  have e := a k p 0 (by omega)
  rw [recover_read,recover_read] at e
  simp only [readAt,run,Int.natCast_zero,Int.sub_zero,Prod.mk.injEq] at e
  by_cases l : i=j-2*k-1
  · rw [l,e.1]
  · rw [show i=j-2*k by unfold k at *;omega,e.2]

theorem exterior (xs : Records) (x : Bool) (i : Int) (hi : 2≤i) :
    row xs x i = false := by
  have a : ∀ j ≥ (0:Int), initial xs x j = false := by
    intro j hj
    by_cases z : j=0
    · subst j
      change (raw xs x 0).2 = false
      rfl
    exact blank xs x j (by omega)
  have b (j : Int) (hj : 1≤j) : run (initial xs x) 1 j = false := by
    change localRule (initial xs x (j-1)) (initial xs x j) (initial xs x (j+1)) = _
    rw [a _ (by omega),a _ (by omega),a _ (by omega)]
    rfl
  change localRule (run _ 1 (i-1)) (run _ 1 i) (run _ 1 (i+1)) = _
  rw [b _ (by omega),b _ (by omega),b _ (by omega)]
  rfl

theorem header (xs : Records) (x : Bool) :
    row xs x (-3) = true ∧ row xs x (-2) = x ∧ guard (row xs x) (-2) := by
  have h : Point (pairAt (initial xs x) 0) 2 xs x := orbit xs x 0
  have e := h.here
  rw [Sweep.physical,Prod.mk.injEq] at e
  exact ⟨e.1,e.2,(active_iff (blank xs x) 0 (by decide : 0<2)).mp h.active⟩

theorem same_head (i : Int) (hi : -43≤i) : base i = setup i := by
  by_cases le : i≤ -2
  · have e : readAt base (-2) = fuel := at_row [] true 0
    apply same_cells (j:=-2) (n:=21) _ i (by omega) le
    rw [e]
    exact fun j hj => (head_read j hj).symm
  have h : guard base (-2) := (header [] true).2.2
  have e : i= -1 ∨ i=0 ∨ i=1 ∨ 2≤i := by omega
  rcases e with e|e|e|e
  · subst i;exact h.1.trans ((by decide : false=headBits.testBit 42).trans (setup_head 42 (by decide)))
  · subst i;exact h.2.1.trans ((by decide : false=headBits.testBit 43).trans (setup_head 43 (by decide)))
  · subst i;exact h.2.2.trans ((by decide : true=headBits.testBit 44).trans (setup_head 44 (by decide)))
  · exact (exterior [] true _ e).trans (setup_blank _ e).symm

theorem base_return (i : Int) (hi : i≤ -44) : right base 28 i = base (i+40) := by
  have a : readAt (run base 28) (-16) = inward fuel := suffix [] true 1
  have b : readAt base (-4) = inward fuel := suffix [] true 0
  have e := read_equal (a.trans b.symm) (i+↑(28:Nat)) (by omega)
  rwa [show i+↑(28:Nat)-(-16)+(-4)=i+40 by omega] at e

theorem witness : base = setup := by
  have a (k : Nat) : ∀ i ≥ -43-(k:Int), base i=setup i := by
    induction k with
    | zero => simpa using same_head
    | succ k ih =>
      intro i hi
      by_cases le : -43-(k:Int)≤i
      · exact ih _ le
      apply Spatial.cancel (t:=28) (fun _ _ _ => ih _ (by omega))
      rw [base_return _ (by omega),setup_return _ (by omega),ih _ (by omega)]
  funext i
  exact a (-i).toNat _ (by omega)

theorem joined (xs : Records) (x : Bool) :
    EqualTo (right (row xs x) (28*xs.length)) (right base (28*xs.length))
      (-4-40*xs.length) := by
  have a := suffix xs x xs.length
  have b := suffix [] true xs.length
  rw [List.drop_length] at a
  rw [List.drop_nil] at b
  intro i hi
  exact read_injective (a.trans b.symm) (i+↑(28*xs.length:Nat)) (by omega)

end Rule30.Diagonal.Packets.Mini
