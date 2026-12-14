import Rule30.RecurrentCascade

/-!
A change at a live address is archived at the same time as all its
downstream effects. One comparison changes just one physical gate.
Every statement here concerns that one comparison orbit, without
any separate edits to the archive.
-/
namespace Rule30.Recurrent.Line

def struck (qs : List Instruction) (a b : Bool) (i n : Nat) : Row :=
  Ruler.frame (toggle (Ruler.frame (board qs a b i) 4) (address i)) (13*(epoch n-epoch i))

theorem delta (i k : Nat) : epoch (i+k+1) = epoch i + delay sparse i k := by
  induction k with
  | zero => rw [Nat.add_zero,epoch,delay,length]
  | succ k ih =>
    rw [show i+(k+1)+1=i+k+1+1 by omega,epoch,delay,length]
    omega

theorem compare_origin (x : Row) (i : Nat) :
    toggle (Ruler.frame x 4) (address i) =
      fun j => Far.emit (fetch x i) true (j-( -(19*(epoch i:Int))-4)) := by
  funext j
  change toggle (Ruler.frame x 4) (address i) j =
    toggle (run (fetch x i) 4) 72 (j-(-(19*(epoch i:Int))-4))
  unfold toggle fetch Ruler.frame address
  rw [translate]
  simp only [show j-(-(19*(epoch i:Int))-4)-19*(epoch i:Int) = j+4 by omega,
    show (j-(-(19*(epoch i:Int))-4)=72) = (j=68-19*(epoch i:Int)) by
      apply propext;omega]
  rfl

theorem at_front (qs : List Instruction) (a b : Bool) (i : Nat) :
    fetch (board qs a b i) i = stage sparse qs a b i := by
  rw [board,placed,stage,counts]

theorem hit (qs : List Instruction) (a b : Bool) (i k : Nat) :
    struck qs a b i (i+k+1) (address (i+k+1)) =
      (result a b qs (i+k+1) ^^ change qs i k) := by
  rw [← (propagation sparse qs a b i k).output.2]
  unfold struck
  rw [compare_origin,at_front,Ruler.frame,translate]
  unfold gate following
  rw [translate,← run_add,address]
  have u := delta i k
  have v := grows (i+k)
  have w := distance (show i ≤ i+k by omega)
  unfold time site
  congr 1 <;> omega

theorem blank_hit (qs : List Instruction) (a b : Bool) (i n : Nat) :
    Blank (struck qs a b i n) := by
  have v : Blank (Ruler.frame (board qs a b i) 4) :=
    ((origin_blank sparse qs a b).future _).future _
  apply Blank.future
  intro j hj
  rw [toggle,if_neg (by unfold address;omega)]
  exact v j hj

theorem retains (qs : List Instruction) (a b : Bool) {i u n : Nat} (le : i ≤ u) (late : u ≤ n)
    (j : Nat) (old : j ≤ u) :
    struck qs a b i n (address j) = struck qs a b i u (address j) := by
  induction late with
  | refl => rfl
  | @step n p ih =>
    have a0 := distance le
    have a1 := distance p
    have a2 := distance old
    have eq : struck qs a b i (n+1) =
        Ruler.frame (struck qs a b i n) (13*wait (epoch n)) := by
      unfold struck
      rw [← Ruler.add,epoch]
      rw [show 13*(epoch n+wait (epoch n)-epoch i) =
        13*(epoch n-epoch i)+13*wait (epoch n) by omega]
    rw [eq,(blank_hit _ _ _ _ _).fixed n _ (by unfold address; omega),ih]

theorem before_hit (qs : List Instruction) (a b : Bool) (i n j : Nat)
    (le : i ≤ n) (old : j < i) :
    struck qs a b i n (address j) = result a b qs j := by
  rw [retains qs a b (Nat.le_refl i) le j (by omega)]
  have p := apart_address old
  rw [struck,Nat.sub_self,Nat.mul_zero,Ruler.origin,toggle,if_neg (by omega)]
  exact (board_outputs qs a b i j (by omega)).1

theorem at_hit (qs : List Instruction) (a b : Bool) (i n : Nat) (le : i ≤ n) :
    struck qs a b i n (address i) = !(result a b qs i) := by
  rw [retains qs a b (Nat.le_refl i) le i (Nat.le_refl _),
    struck,Nat.sub_self,Nat.mul_zero,Ruler.origin,toggle,if_pos rfl]
  exact congrArg Bool.not (board_outputs qs a b i i (Nat.le_refl _)).1

theorem after_hit (qs : List Instruction) (a b : Bool) (i n k : Nat)
    (le : i+k+1 ≤ n) :
    struck qs a b i n (address (i+k+1)) = (result a b qs (i+k+1) ^^ change qs i k) := by
  rw [retains qs a b (by omega : i ≤ i+k+1) le _ (Nat.le_refl _)]
  exact hit _ _ _ _ _

end Rule30.Recurrent.Line
