import Rule30.RecurrentProgram
import Rule30.RecurrentAddresses

/-!
A single programmed row creates an unbounded number of simultaneously
readable instruction records. Each includes two command bits, the
computed selector, and enough local program to execute the instruction
again. Every record uses the same right-moving address on every later
visit.
-/
namespace Rule30.Recurrent.Line

def sparse (n : Nat) : Nat := (wait (epoch n)-40)/8

theorem length (n : Nat) : duration sparse n = wait (epoch n) := by
  have u : span (epoch n) < 2^(span (epoch n)) := Nat.lt_two_pow_self
  have v : 1800 ≤ span (epoch n) := by unfold span;omega
  unfold duration sparse wait
  omega

theorem counts (n : Nat) : count sparse n = epoch n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count,ih,length,epoch]

theorem origin_blank (d : Schedule) (qs : List Instruction) (a b : Bool) :
    Blank (start d qs a b) := by
  intro i hi
  have u := Cascade.ahead (input d qs a b) 255
    (fun j hj => fixed_right _ _ _ _ _ (by omega)) 416 (863-i) (by omega)
  unfold Cascade.frame at u
  rw [show 255+↑(416:Nat)-(863-i)=i-6*↑(32:Nat) by omega] at u
  exact u

theorem placed (x : Row) (i : Nat) :
    fetch (snapshot x i) i = frame x (epoch i) := by
  funext j
  unfold snapshot fetch Ruler.frame frame
  congr 1
  omega

theorem recovered {x : Row} (h : Blank x) (n i : Nat) (le : i ≤ n)
    (j : Int) (lo : -832-19*(epoch i:Int) ≤ j) :
    fetch (snapshot x n) i j = frame x (epoch i) j := by
  induction le with
  | refl => rw [placed]
  | @step n le ih =>
    have u : Blank (snapshot x n) := h.future _
    have a := distance le
    rw [next_snapshot,fetch,u.fixed n _ (by unfold address; omega)]
    exact ih

/-- The simultaneous board, in coordinates moving right by one site per tick. -/
def board (qs : List Instruction) (a b : Bool) := snapshot (start sparse qs a b)

theorem physical (qs : List Instruction) (a b : Bool) (n : Nat) (i : Int) :
    board qs a b n i =
      run (input sparse qs a b) (416+13*epoch n) (i-192+13*(epoch n:Int)) := by
  unfold board snapshot start Ruler.frame frame
  rw [translate,← run_add]
  congr 1
  omega

theorem same (qs : List Instruction) (a b : Bool) (n i : Nat) (le : i ≤ n)
    (j : Int) (lo : -832 ≤ j) :
    fetch (board qs a b n) i j = stage sparse qs a b i j := by
  rw [stage,counts]
  exact recovered (origin_blank _ _ _ _) _ _ le _ (by omega)

def record (x : Row) (q : Instruction) (g : Bool) :=
  x (-13) = q.1 ∧ x (-11) = q.2 ∧ read (run x 3) 71 = (true,false,!g) ∧ run x 4 72 = g

theorem records (qs : List Instruction) (a b : Bool) (n i : Nat) (le : i ≤ n) :
    record (fetch (board qs a b n) i) (letter qs i) (result a b qs i) := by
  have p := same qs a b n i le
  have r := issue sparse qs a b i
  have h := (running sparse qs a b i).output
  have f (t : Nat) (j : Int) (lo : -832 ≤ j-t) :
      run (fetch (board qs a b n) i) t j = run (stage sparse qs a b i) t j :=
    light_cone (fun k low _ => p k (by omega))
  rw [record,p (-13) (by decide),p (-11) (by decide),read,
    f 3 _ (by decide),f 3 _ (by decide),f 3 _ (by decide),f 4 _ (by decide)]
  exact ⟨r.sites.1,r.sites.2,h⟩

/-- At each ordinary visit the active record sends its actual gate
output into the next instruction. The comparison changes only that
output. The same unread tape and the selected legal packet survive. -/
theorem Setup.routed {x y : Row} {q : Instruction} {g : Bool}
    (r : Setup x y q g) (e : Bool) :
    Far.emit x e 72 = (g ^^ e) ∧
    run (Far.emit x e) 520 (-168) = choose q (g ^^ e) := by
  have u : gate x 0 = g := (At.output r).2
  constructor
  · cases e
    · change gate x 0 = (g ^^ false)
      simp [u]
    · rw [Far.emit,if_pos rfl,edit_output,u]
      simp
  · have v := (r.write e).output.2
    unfold gate at v
    rw [translate,← run_add] at v
    exact v

/-- Distance between any two different records exceeds a whole
40-turn response cone. -/
theorem apart_address {i j : Nat} (lt : i < j) :
    address j + 2000 < address i := by
  have p : span (epoch i) < 2^(span (epoch i)) := Nat.lt_two_pow_self
  have h : epoch (i+1) ≤ epoch j := distance lt
  rw [epoch,wait] at h
  have z : 1800 ≤ span (epoch i) := by unfold span;omega
  unfold address
  omega

end Rule30.Recurrent.Line
