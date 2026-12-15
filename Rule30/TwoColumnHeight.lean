import Rule30.TwoColumnRouteLimit

/-! A repeat of the control label and the second register can
be pumped if X stays positive and has not decreased. The repeat
is therefore impossible on a first-halt prefix. -/
namespace Rule30.Two.Column.Path.Height
open Reach
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {s : State m} {h i j n : Nat}

theorem add (p : Table m) (s : State m) (i j : Nat) :
    stateAt p s (i+j)=stateAt p (stateAt p s i) j := by
  unfold stateAt
  induction i generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih => rw [Nat.succ_add,iterateSource,iterateSource];exact ih _

theorem last (p : Table m) (s : State m) (i : Nat) :
    stateAt p s (i+1)=step p (stateAt p s i) := add p s i 1

theorem drop (a : First.atStep p s h) (l : i≤h) :
    First.atStep p (stateAt p s i) (h-i) := by
  refine ⟨?_,?_⟩
  · change stopped p (stateAt p (stateAt p s i) (h-i))
    rw [← add,Nat.add_sub_of_le l]
    exact a.1
  intro j u
  change ¬stopped p (stateAt p (stateAt p s i) j)
  rw [← add]
  exact a.2 _ (by omega)

theorem distinct (a : First.atStep p s h) (e : i<j) (l : j≤h) :
    stateAt p s i≠stateAt p s j := by
  intro w
  have k : stopped p (stateAt p (stateAt p s j) (h-j)) := (drop a l).1
  rw [← w,← add] at k
  exact a.2 (i+(h-j)) (by omega) k

def up (s : State m) (d : Nat) : State m := ⟨s.pc,s.x+d,s.y⟩

theorem shift (g : ∀ i, i<n → 0<(stateAt p s i).x) (d : Nat) :
    stateAt p (up s d) n=up (stateAt p s n) d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [last,last p s,ih (fun i l => g i (by omega))]
    have v := g n (by omega)
    generalize stateAt p s n=c at v ⊢
    cases e : p c.pc with
    | decX a b =>
      have k : c.x+d≠0 := by omega
      simp [up,step,e,k,Nat.ne_of_gt v]
      omega
    | decY a b => by_cases u : c.y=0 <;> simp [up,step,e,u]
    | _ => simp [up,step,e,Nat.add_right_comm]

theorem pump (g : ∀ i, i<n → 0<(stateAt p s i).x) (d : Nat)
    (u : stateAt p s n=up s d) (k : Nat) :
    stateAt p s (n*k)=up s (d*k) := by
  induction k with
  | zero => simp [stateAt,iterateSource,up]
  | succ k ih =>
    rw [Nat.mul_succ,add,ih,shift g,u]
    simp [up,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem falls (a : First.atStep p s h) (e : i<j) (l : j≤h)
    (v : (stateAt p s i).pc=(stateAt p s j).pc)
    (w : (stateAt p s i).y=(stateAt p s j).y)
    (g : ∀ k, i≤k → k<j → 0<(stateAt p s k).x) :
    (stateAt p s j).x<(stateAt p s i).x := by
  by_cases b : (stateAt p s j).x<(stateAt p s i).x
  · exact b
  let t := stateAt p s i
  let d := (stateAt p s j).x-t.x
  let n := j-i
  have p0 : 0<n := by unfold n;omega
  have u : stateAt p t n=up t d := by
    unfold t n
    rw [← add,Nat.add_sub_of_le (Nat.le_of_lt e),up,v,w]
    have z : (stateAt p s i).x+d=(stateAt p s j).x := by unfold d t;omega
    rw [z]
  have q (k : Nat) (r : k<n) : 0<(stateAt p t k).x := by
    rw [show t=stateAt p s i from rfl,← add]
    exact g _ (by omega) (by unfold n at r;omega)
  let m0 := h-i
  have rem : m0%n<n := Nat.mod_lt _ p0
  have x : stopped p (stateAt p t m0) := (drop a (i:=i) (by omega)).1
  have parts : m0=n*(m0/n)+m0%n := (Nat.div_add_mod _ _).symm
  rw [parts,add,pump q d u,shift (n:=m0%n) (fun k r => q k (by omega))] at x
  exact False.elim ((drop a (i:=i) (by omega)).2 (m0%n)
    (by unfold n m0 at *;omega) x)

end Rule30.Two.Column.Path.Height
