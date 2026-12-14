import Rule30.NorRead

/-!
A computed NOR output is another writable site. Changing that one
site changes a later visit's operand, leaving the right context
and the rest of an arbitrarily long continuation intact.
-/
namespace Rule30.NorSweep
open Counter Pulse BlockReturn Writeback

variable {j : Int} {t u w : Nat}

/-- Shift the return forward by one tick. The two sites lost on the
right are the exact light-cone cost. A large period is used only to
lift an arbitrary edited row back by one step. -/
theorem shift_return (rt : Returned one j (w+2) t u) :
    Returned one j w (t+1) (u+1) := by
  refine ⟨Nat.add_le_add_right rt.order _,?_⟩
  intro y high i lo hi
  let b := (j+↑w).toNat
  let m := (-j).toNat
  let p := delay b m
  have pos : 0 < p := Nat.two_pow_pos _
  have low : -(m:Int) ≤ j := by unfold m;omega
  have bg : Blank one (b:Int) := by
    intro k hk
    exact decide_eq_false (by omega)
  have by_ : Blank y (b:Int) := by
    intro k hk
    exact (high k (by unfold b at hk;omega)).trans (front bg _ _ hk)
  let z := cell y (p-1)
  have pre : Above j (cell z 1) y := by
    intro k hk
    unfold z
    rw [← step_rows,show p-1+1=0+delay b m by unfold p at *;omega,
      periodic by_ 0 m k (by omega),Pulse.start]
  have align : Above (j+↑(w+2:Nat)) z (cell one t) := by
    intro k hk
    have e := high.after (p-1) k (by omega)
    rw [← step_rows,show t+1+(p-1)=t+delay b m by unfold p at *;omega,
      periodic bg _ _ _ (by omega)] at e
    exact e
  rw [show u+1-(t+1)=u-t by omega]
  apply (pre.after (u-t) i lo).symm.trans
  rw [← step_rows,Nat.add_comm 1,step_rows]
  apply Eq.trans _ (pre i lo)
  apply light_cone
  intro k a c
  exact rt.same z align k (by omega) (by omega)

namespace Schedule
variable {f : Family} {d n k l : Nat} (q : Schedule f d n)

/-- This test changes the cell where the gate has actually written
its answer, one tick after a read. It does not touch either input. -/
def editOutput (k : Nat) (z : Bool) :=
  put (cell one (q.early k+1)) (q.loc-1) z

theorem stored (q : Schedule f (d+1) n) {k l : Nat} (h : k ≤ l) (hl : l ≤ n) (z : Bool) :
    let j := q.loc-2
    let op := command (f.index (q.aIndex l)) (q.offset+1)
    Prepared (cell (q.editOutput k z) (q.early l-q.early k)) j d (q.early l+1) op z := by
  intro j op
  have rt := q.return_early h hl
  rw [show left q.loc (d+1) = left j d by unfold j left;omega,
    show width (d+1) = width d+2 by unfold width;omega] at rt
  have next := shift_return rt
  have equal : Above (j+2) (q.editOutput k z) (cell one (q.early k+1)) := by
    intro i hi
    exact if_neg (by unfold j at hi;omega)
  have source : Prepared (q.editOutput k z) j d (q.early k+1)
      (cell one (q.early k+1) j) z := by
    refine ⟨equal,?_,?_,?_⟩
    · intro i _ hi;exact if_neg (by unfold j at hi;omega)
    · exact if_neg (by unfold j;omega)
    unfold editOutput
    rw [put,if_pos (by unfold j;omega)]
  have out := source.recur next
  have nominal := next.same (cell one (q.early k+1)) (fun _ _ => rfl) j
    (by unfold left;omega) (by rw [width_end];omega)
  rw [← step_rows,Nat.add_sub_of_le next.order] at nominal
  have g := f.here (i:=q.aIndex l) (s:=q.offset+1) (Nat.le_succ_of_le (q.active l hl))
  rw [show f.time (q.aIndex l) (q.offset+1) = q.early l + 1 by
    unfold early Family.time visit;omega,show f.site (q.offset+1) = j by
    unfold j loc Family.site address;omega] at g
  rw [← nominal,g.op,show q.early l+1-(q.early k+1)=q.early l-q.early k by omega] at out
  exact out

/-- At every later selected early visit the one edited bit is delivered
as the operand of the next NOR. The following d commands are supplied
by the original orbit. -/
theorem used (q : Schedule f (d+1) n) {k l : Nat} (h : k ≤ l) (hl : l ≤ n) (z : Bool)
    (r : Nat) (hr : r ≤ d) :
    let i := f.index (q.aIndex l)
    let word := fun p => command i (q.offset+1+p)
    Gate (cell (q.editOutput k z) (q.early l-q.early k+r))
      (q.loc-2-2*r) (word r) (fold word z r) := by
  intro i word
  have eq : input i (q.offset+1) (command i (q.offset+1)) = word := by
    funext p
    by_cases e : p=0
    · simp [input,word,e]
    simp [input,word,e]
  have saved := q.stored h hl z
  dsimp only at saved
  rw [← show f.time (q.aIndex l) (q.offset+1) = q.early l + 1 by
    unfold early Family.time visit;omega,← show f.site (q.offset+1) = q.loc-2 by
    unfold loc Family.site address;omega] at saved
  have proof := saved.execute (Nat.le_succ_of_le (q.active l hl)) r hr
  rw [← step_rows,show f.site (q.offset+1) = q.loc-2 by unfold loc Family.site address;omega,
    show input (f.index (q.aIndex l)) (q.offset+1)
      (command (f.index (q.aIndex l)) (q.offset+1)) = word from eq] at proof
  exact proof

/-- A single result edit changes the entire later trace of this
right-moving bit, including the intervening late visits. -/
theorem persistent (k : Nat) (hk : k ≤ n) (t : Nat) :
    cell (q.editOutput k false) t (q.loc-1) ≠
      cell one (q.early k+1+t) (q.loc-1) := by
  rw [step_rows]
  apply live
  · rw [editOutput,put,if_pos rfl,(q.alternates k hk).2.1]
    decide
  intro i hi
  exact if_neg (by omega)

end Schedule
end Rule30.NorSweep
