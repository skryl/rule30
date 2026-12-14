import Rule30.ForwardBorrowEncoding

/-!
Two arbitrary binary words. An exact physical flag compares the first
with zero and controls the decrement of the second. One substituted
physical site on a separate prepared run changes the later arithmetic
at every positive width. See FORWARD_BORROW.md.
-/
namespace Rule30.Twin.Dual.Borrow
open RingScan
open Storage (point on_row pack installed toggle)

def initialWord (x : Row) (n i : Nat) :=
  read (point x (loadDate n i)) (port i)
def finalWord (x : Row) (n i : Nat) :=
  read (point x (firstDate n (i+1))) (port i)
def futureWord (x : Row) (n i k : Nat) :=
  read (point x (afterCut n i (k+1))) (port (i+1+k))

theorem initial_read (x : Tape) (n : Nat) : initialWord (row x) n=input x n := by
  funext i;rw [initialWord,on_row];rfl

theorem final_read (x : Tape) (n : Nat) : finalWord (row x) n=result x n := by
  funext i;rw [finalWord,on_row];rfl

theorem future_read (x : Tape) (n i : Nat) : futureWord (row x) n i=lane x n i := by
  funext j;rw [futureWord,on_row];rfl

variable (wall : Wall) (v w : List Bool)

def ordinaryRow := (wall.encoding original).row (pack (enable::layout v w))

/-- The flag is one literal site. Its truth is equivalent both to the
original first word being zero and to its update being all ones. -/
theorem machine (n : Nat) (a : 0<w.length) :
    let x := ordinaryRow wall v w
    let t := firstDate n (v.length+1)
    let bit := run x t ((t:Int)-↑(port v.length+14))
    let j := v.length+1
    word (initialWord x n) 0 v.length=value v ∧ word (initialWord x n) j w.length=value w ∧
    (bit=true ↔ value v=0) ∧ (bit=true ↔ word (finalWord x n) 0 v.length+1=2^v.length) ∧
    (word (finalWord x n) j w.length=value w ↔ value v=0) ∧
    (value v=0 → ∀ r,j≤r → r<j+w.length → finalWord x n r=initialWord x n r) ∧
    (value v≠0 → word (finalWord x n) j w.length+1=
      value w+2^w.length*(!point x (firstDate n (j+w.length)) (port (j+w.length)+2)).toNat) := by
  dsimp only [ordinaryRow]
  rw [wall.ordinary,initial_read,final_read,on_row]
  have z (x : Tape) (t j : Nat) : run (row x) t ((t:Int)-↑j)=atTime x t j :=
    congrFun (on_row x t) j
  rw [z]
  exact two_words v w n a

def preparedRow (n : Nat) :=
  (wall.encoding (fun h u => prepared h u n)).row (pack (enable::layout v w))
def changedRow (n : Nat) :=
  (wall.encoding (fun h u => comparison h u n v.length trigger)).row (pack (enable::layout v w))

variable {n : Nat}

theorem high_cell (a : v.length≤n) (j : Nat) :
    let p := script v w
    let x := atTime (prime enable p n) (atCut n v.length)
    let y := atTime (variant enable p n v.length trigger) (atCut n v.length)
    y j=if j=port v.length+14 then !x j else x j := by
  let p := script v w
  have u : read (stage (seed enable p) (v.length+1)) (port v.length)=⟨true,true⟩ := by
    rw [next,(active enable p v.length).packet.middle_data]
    have q : p v.length=trigger := gate_slot v w
    rw [q,(gate _).1]
  dsimp only
  rw [substitution _ _ a,at_prime _ _ a,write,replace,replace]
  by_cases b : j=port v.length+14
  · subst j
    rw [if_pos rfl,if_pos rfl,show stage (seed enable (script v w)) (v.length+1)
      (port v.length+14)=true from congrArg Pair.b u];rfl
  rw [if_neg b,if_neg b]
  split
  · subst j;exact (congrArg Pair.a u).symm
  rfl

/-- The complete infinite rows agree except at the indicated site. -/
theorem one_physical_site (a : v.length≤n) (j : Int) :
    let t := atCut n v.length
    run (changedRow wall v w n) t j=if j=(t:Int)-↑(port v.length+14)
      then !(run (preparedRow wall v w n) t j) else run (preparedRow wall v w n) t j := by
  let t := atCut n v.length
  have at_site (x : Tape) : run (row x) t j=row (atTime x t) (j-↑t) := by
    rw [RingScan.saved,show j-↑t+↑t=j by omega]
  dsimp only [preparedRow,changedRow]
  rw [wall.altered,wall.primed,at_site,at_site,row,row]
  by_cases b : j-↑t>0
  · rw [if_pos b,if_pos b,if_neg (by unfold t at *;omega)]
  rw [if_neg b,if_neg b]
  have z := high_cell v w a (-(j-↑t)).toNat
  dsimp only [script] at z
  rw [z]
  unfold t
  split <;> split <;> first | rfl | omega

/-- The same comparison works at all positive widths, with zeros
beyond the end of the arbitrary second word. -/
theorem switched (a : v.length≤n) (k : Nat) (t : 0<k) :
    word (futureWord (preparedRow wall v w n) n v.length) 0 k ≠
    word (futureWord (changedRow wall v w n) n v.length) 0 k := by
  rw [preparedRow,changedRow,wall.primed,wall.altered,future_read,future_read,
    ← primed enable (installed (layout v w)) a]
  have g := gate_slot v w
  unfold script at g
  intro same
  have q := (exact_switch enable (installed (layout v w)) a (by rw [g];rfl)
    (full_target v w k) t _ _).mp same
  rw [g,(gate _).1] at q
  contradiction

end Rule30.Twin.Dual.Borrow
