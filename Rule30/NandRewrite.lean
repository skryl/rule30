import Rule30.NandStore

/-!
One-cell writes in the recurrent NAND store.

At a chosen instruction a diagnostic copy changes its command, leaving
all other sites as they were. The complete store can be used again at
the same rate. The next pass runs the new program, with every other
command intact. The same theorem applies again in any order.
-/
namespace Rule30.NandStore
open Pulse Packet Writeback

variable {x : Row} {a b : Bool} {w : Program} {m n i j : Nat}

/-- One tick later the spacer is independent as well. -/
theorem At.clear (h : At x n a b) (z : Bool) (t : Nat)
    (j : Int) (hj : j + 2*↑(t+2:Nat) ≤ addr n-1) :
    cell (NandStore.set x n z) (t+2) j = cell x (t+2) j := by
  induction t generalizing j with
  | zero =>
    rw [tick,tick x,h.shield z 0 j (by omega),h.shield z 0 (j+1) (by omega)]
    by_cases edge : j = addr n-5
    · have marker : cell x 1 (j+1) = true := by
        have zero_ := h 2 (by decide)
        have low : x (addr n-4) = false := by
          rw [show addr n-4 = addr n-6+↑(2:Nat) by omega,← zero_]
          cases a <;> cases b <;> decide
        rw [tick,Pulse.start,Pulse.start,Pulse.start,show j+1 = addr n-4 by omega,
          low,show addr n-4+1 = addr n-3 by omega,h.guard]
        simp
      simp [marker]
    rw [h.shield z 0 (j+2) (by omega)]
  | succ t ih =>
    rw [tick,tick x,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

/-- The six setup cells exclude the running operand. -/
def Setup (x : Row) (i : Nat) (b : Bool) := Has x (addr i-6) 6 (gate false b)

theorem At.setup (h : At x i a b) : Setup x i b := by
  have ok : agree 6 (gate a b) (gate false b) = true := by
    cases a <;> cases b <;> decide
  exact Has.replace h (by decide) ok

theorem Setup.complete (h : Setup x i b) (p : x (addr i) = a) : At x i a b := by
  intro k hk
  by_cases small : k < 6
  · have ok (j : Fin 6) (r t : Bool) :
        (gate r t).testBit j.val = (gate false t).testBit j.val := by
      decide +revert +kernel
    exact (ok ⟨k,small⟩ a b).trans (h _ small)
  rw [show k=6 by omega,show addr i-6+↑(6:Nat) = addr i by omega,p]
  cases a <;> cases b <;> decide

theorem prepare (blank : Blank x 0) (first : x 0 = a)
    (gates : ∀ j < m, Setup (cell x (stamp j)) j (w j)) : Ready x m a w := by
  refine ⟨blank,first,?_⟩
  intro j hj
  induction j with
  | zero => exact (gates _ hj).complete (by simpa [stamp,addr,eval] using first)
  | succ j ih =>
    apply (gates _ hj).complete
    rw [stamp,Nat.mul_succ,step_rows]
    exact (ih (by omega)).next

def change (w : Program) (i : Nat) (z : Bool) := fun j => if j = i then z else w j

def written (x : Row) (m i : Nat) (z : Bool) :=
  cell (set (cell x (stamp i)) i z) (period m - stamp i)

theorem time_bound (hi : i < m) : stamp i < period m := by
  have h := Nat.lt_two_pow_self (n:=6*m)
  unfold stamp period delay
  rw [Nat.zero_add]
  omega

private theorem open_right (h : Blank x 0) (i : Nat) (z : Bool) :
    Blank (set (cell x (stamp i)) i z) 0 := by
  intro j hj
  rw [set,put,if_neg (by unfold addr;omega)]
  exact front h _ j hj

/-- Sites to the right of the write at all future times. -/
theorem right (h : Blank x 0) (hi : i < m) (z : Bool)
    (t : Nat) (j : Int) (hj : addr i-2 < j) :
    cell (written x m i z) t j = cell x t j := by
  have bound := time_bound hi
  let s := period m - stamp i + t
  have equal : cell (set (cell x (stamp i)) i z) s j = cell (cell x (stamp i)) s j :=
    light_cone (fun k lo _ => if_neg (by omega))
  rw [written,← step_rows,equal,← step_rows,
    show stamp i+s = t+period m by unfold s;omega]
  exact periodic (L:=0) h t (6*m) j (by unfold addr at hj;omega)

/-- At and after the write time in the new pass we can compare with
the actual intervention, followed by ordinary dynamics. -/
theorem later (h : Blank x 0) (hi : i < m) (z : Bool) (t : Nat)
    (j : Int) (hj : -(↑(6*m:Nat):Int) ≤ j) :
    cell (written x m i z) (stamp i+t) j =
      cell (set (cell x (stamp i)) i z) t j := by
  have bound := time_bound hi
  rw [written,← step_rows,
    show period m - stamp i + (stamp i+t) = t+period m by omega]
  exact periodic (L:=0) (open_right h i z) _ _ _ hj

theorem Ready.first_use (h : Ready x m a w) (hi : i < m) (z : Bool) :
    let e := set (cell x (stamp i)) i z
    e (addr i) = eval a w i ∧ e (addr i-2) = z ∧
    cell e 3 (addr (i+1)) = nand (eval a w i) z := by
  have g := (h.windows i hi).set z
  exact ⟨g.data,g.command,g.next⟩

/-- A change at the instant of computation writes a new command into
storage. Earlier output windows and all later command cells have their
original contents when the next pass reaches them. Later operands and
results are recomputed using the new command. -/
theorem Ready.write (h : Ready x m a w) (hi : i < m) (z : Bool) :
    Ready (written x m i z) m a (change w i z) := by
  apply prepare
  · intro j hj
    exact front (open_right h.blank i z) _ j hj
  · have p := right h.blank hi z 0 0 (by unfold addr;omega)
    simp only [start] at p
    exact p.trans h.start
  intro j hj k hk
  by_cases earlier : j < i
  · rw [right h.blank hi _ _ _ (by unfold addr;omega),change,if_neg (by omega)]
    exact (h.windows j hj).setup k hk
  by_cases eq : j = i
  · subst j
    have p := later h.blank hi z 0 (addr i-6+↑k) (by unfold addr;omega)
    rw [Nat.add_zero,Pulse.start] at p
    rw [p,change,if_pos rfl]
    exact ((h.windows i hi).set z).setup k hk
  let t := stamp j - stamp i - 2
  have total : stamp j = stamp i + (t+2) := by unfold t stamp;omega
  rw [total,later h.blank hi _ _ _ (by unfold addr;omega),
    (h.windows i hi).clear _ _ _ (by unfold addr;unfold stamp at total;omega),
    ← step_rows,← total,change,if_neg eq]
  exact (h.windows j hj).setup k hk

/-- Any number of unchanged revolutions may intervene before the
next use or the next write, independently at every address. -/
theorem Ready.replay (h : Ready x m a w) (hi : i < m) (z : Bool) (k : Nat) :
    let e := set (cell x (stamp i)) i z
    Ready (cell e (period m - stamp i + k*period m)) m a (change w i z) := by
  dsimp only
  rw [step_rows]
  exact (h.write hi z).again k

/-- A finite diagnostic history. An entry prescribes the number of
passes to leave undisturbed, an address and the value assigned there. -/
structure Edit (m : Nat) where
  skip : Nat
  address : Fin m
  bit : Bool

def applyEdits (x : Row) (es : List (Edit m)) :=
  es.foldl (fun y e => written (cell y (e.skip*period m)) m e.address e.bit) x

def updated (w : Program) (es : List (Edit m)) :=
  es.foldl (fun p e => change p e.address e.bit) w

theorem Ready.edits (h : Ready x m a w) (es : List (Edit m)) :
    Ready (applyEdits x es) m a (updated w es) := by
  induction es generalizing x w with
  | nil => exact h
  | cons e es ih =>
    exact ih ((h.again e.skip).write e.address.isLt e.bit)

/-- The same fixed initial seed works for every capacity. Only
the choice of a sufficient return time depends on the capacity. -/
theorem checkpoint (a : Bool) (m : Nat) (es : List (Edit m)) (k : Nat) :
    Ready (cell (applyEdits (initial a) es) (k*period m)) m a (updated fresh es) :=
  ((launch a m).edits es).again k

end Rule30.NandStore
