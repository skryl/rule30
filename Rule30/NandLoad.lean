import Rule30.NandRewrite
import Rule30.Front

/-!
An ordinary initial row for any finite program. All command cells are
prepared without access to the initial data bit. The only nonzero sites
lie in [-6m,0]. Uniqueness of this row also permits a fast compiler
by solving individual bits from right to left.
-/
namespace Rule30.NandStore
open Pulse Packet Writeback

variable {x y : Row} {a : Bool} {w v : Program} {m : Nat}

theorem Ready.unique (h : Ready x m a w) (g : Ready y m a w) : Same (6*m) y x := by
  by_cases same : y = x
  · exact fun j _ => congrFun same j
  have r (j : Int) (hj : 0 < j) : y j = x j := (g.blank _ hj).trans (h.blank _ hj).symm
  obtain ⟨j,first⟩ := exists_rightmost (r:=0) same r
  have neg : j < 0 := by
    by_cases high : j < 0
    · exact high
    exfalso
    by_cases e : j = 0
    · exact first.1 (by rw [e,g.start,h.start])
    exact first.1 (r _ (by omega))
  have early : j < -↑(6*m:Nat) := by
    by_cases later : j < -↑(6*m:Nat)
    · exact later
    exfalso
    let i := (-j-1).toNat / 6
    let k := (j-(addr i-6)).toNat
    have hi : i < m := by unfold i;omega
    have hk : k < 7 := by unfold k addr i;omega
    have eq : addr i-6+↑k = j := by unfold k addr i;omega
    have at_j := (g.windows i hi k hk).symm.trans (h.windows i hi k hk)
    rw [eq] at at_j
    exact live first.1 first.2 (stamp i) at_j
  exact fun i hi => first.2 _ (by omega)

theorem Ready.labels (h : Ready x m a w) (e : ∀ i < m, w i = v i) :
    Ready x m a v := by
  apply prepare h.blank h.start
  intro i hi
  rw [← e i hi]
  exact (h.windows _ hi).setup

private def build (m : Nat) (w : Program) : Nat → Row
  | 0 => initial false
  | n+1 => written (build m w n) m n (w n)

private theorem built (w : Program) (m n : Nat) (hn : n ≤ m) :
    Ready (build m w n) m false (fun i => if i < n then w i else true) := by
  induction n with
  | zero =>
    apply (launch false m).labels
    intro i _
    rw [if_neg (by omega)];rfl
  | succ n ih =>
    apply ((ih (by omega)).write hn (w n)).labels
    intro i hi
    rw [change]
    split <;> rename_i e
    · rw [e,if_pos (by omega)]
    by_cases small : i < n
    · rw [if_pos small,if_pos (by omega)]
    rw [if_neg small,if_neg (by omega)]

/-- The compiler can use the slower returns. Uniqueness proves that
any assembly satisfying the window equations has the same bits. -/
def encode (m : Nat) (a : Bool) (w : Program) : Row := fun j =>
  if j = 0 then a else
  if -↑(6*m:Nat) ≤ j ∧ j < 0 then build m w m j else false

theorem supported (m : Nat) (a : Bool) (w : Program) (j : Int)
    (outside : j < -↑(6*m:Nat) ∨ 0 < j) : encode m a w j = false := by
  rw [encode,if_neg (by omega),if_neg (by omega)]

theorem separate (m : Nat) (a b : Bool) (w : Program) (j : Int) (hj : j ≠ 0) :
    encode m a w j = encode m b w j := by simp [encode,hj]

theorem encoded (m : Nat) (a : Bool) (w : Program) : Ready (encode m a w) m a w := by
  apply prepare (fun j hj => supported m _ _ _ (.inr hj)) (by simp [encode])
  intro i hi k hk
  have ready : Ready (build m w m) m false w :=
    (built w m m (Nat.le_refl _)).labels (fun n hn => if_pos hn)
  apply ((ready.windows i hi).setup k hk).trans
  apply light_cone
  intro j lo high
  unfold addr stamp at lo high
  rw [encode,if_neg (by omega),if_pos (by omega)]

/-- Change one command during an actual run of the encoded row. The
restored strip is exactly the fresh encoding of the modified program. -/
theorem restored_code (h : Ready x m a w) {i : Nat} (hi : i < m) (z : Bool) :
    Same (6*m) (written x m i z) (encode m a (change w i z)) :=
  (encoded _ _ _).unique (h.write hi z)

/-- On a single unmodified orbit each period repeats all NANDs. -/
theorem ordinary (m : Nat) (a : Bool) (w : Program) (i k : Nat) (hi : i < m) :
    let t := k * period m + stamp i
    let y := encode m a w
    cell y t (addr i) = eval a w i ∧
    cell y t (addr i-2) = w i ∧
    cell y (t+3) (addr (i+1)) = nand (eval a w i) (w i) := by
  let t := k * period m + stamp i
  have h : At (cell (encode m a w) t) i (eval a w i) (w i) := by
    rw [show t = k * period m + stamp i from rfl,step_rows]
    exact ((encoded m a w).again k).windows _ hi
  exact ⟨h.data,h.command,by rw [step_rows];exact h.next⟩

end Rule30.NandStore
