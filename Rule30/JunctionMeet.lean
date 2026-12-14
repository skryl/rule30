import Rule30.JunctionQuiet

/-!
Either the left defect or the right signal can arrive first. They can
also arrive on the same tick. Only the ray from the left defect can
change site −1 at that instant. Its left context is immaterial.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Junction
open Ruler

def time (k n : Nat) := 4141*min k n

def verdict (k n : Nat) : Fin 3 := if k<n then 0 else if k=n then 1 else 2

def leftSite (k : Nat) : Int := -1-4141*k

variable {x y : Row} {n k p t : Nat}

theorem arrives (h : Lane .left y 0 (606*n)) (lo : p≤n) (i : Fin 9) :
    watch (run y (4141*p)) i=(if p=n then 123 else 427 : Nat).testBit i.val := by
  have g : Lane .left (frame y (4141*p)) (4141*p) (606*n-4747*p) := by
    have d := (h.left (101*p)).1
    rwa [show 41*(101*p)=4141*p by omega,Nat.zero_add,
      show (606:Int)*n-47*↑(101*p:Nat)=606*n-4747*p by omega] at d
  rw [watch_at]
  by_cases same : p=n
  · subst p
    rw [if_pos rfl]
    by_cases z : i.val=0
    · rw [z,g.early _ (by omega),stock,bit.same (j:=94) (by omega)]
      decide
    have check (a : Fin 9) : 0<a.val →
        Form.left.word.testBit (a.val-1)=(123:Nat).testBit a.val := by
      decide +revert +kernel
    rw [show -1+(i.val:Int)-↑(4141*n:Nat)=606*n-4747*n+↑(i.val-1:Nat) by omega,
      g.2.1.1 _ (by change i.val-1<25;omega)]
    exact check _ (by omega)
  have check (a : Fin 9) : bit (94+a.val)=(427:Nat).testBit a.val := by
    decide +revert +kernel
  rw [if_neg same,g.early _ (by omega),stock,bit.same (j:=94+i.val) (by omega)]
  exact check i

theorem guard (d : Rightmost x y (leftSite k)) (lt : t<4141*k) :
    watch (run x t)=watch (run y t) := by
  funext i
  rw [watch_at,watch_at]
  exact (Ruler.front d t).2 _ (by unfold leftSite;omega)

theorem switchBit (d : Rightmost x y (leftSite k)) (lo : p≤k) (i : Fin 9) :
    watch (run x (4141*p)) i=
      (watch (run y (4141*p)) i ^^ decide (p=k ∧ i.val=0)) := by
  rw [watch_at,watch_at]
  have e := Ruler.front d (4141*p)
  by_cases s : p=k ∧ i.val=0
  · rw [decide_eq_true s,show -1+(i.val:Int)-↑(4141*p:Nat)=leftSite k by unfold leftSite;omega]
    have f := e.1
    generalize frame x (4141*p) (leftSite k)=u at f ⊢
    generalize frame y (4141*p) (leftSite k)=v at f ⊢
    cases u <;> cases v <;> first | rfl | contradiction
  rw [decide_eq_false s,Bool.xor_false,e.2 _ (by unfold leftSite;omega)]

theorem first (h : Lane .left y 0 (606*n)) (d : Rightmost x y (leftSite k)) :
    (∀ t<time k n, ¬stop (run x t)) ∧ report (run x (time k n)) (verdict k n) := by
  constructor
  · rintro t lt ⟨a,ha⟩
    unfold time at lt
    rw [report,guard d (by omega)] at ha
    exact silent h (by omega) a ha
  intro i
  rw [time,switchBit d (by omega),arrives h (by omega)]
  by_cases lt : k<n
  · rw [if_neg (by omega),verdict,if_pos lt,Nat.min_eq_left (by omega)]
    simp only [true_and]
    revert i
    decide +kernel
  by_cases eq : k=n
  · subst k
    rw [show min n n=n by omega,if_pos rfl,verdict,if_neg lt,if_pos rfl]
    simp only [true_and]
    revert i
    decide +kernel
  rw [if_pos (by omega),decide_eq_false (by omega),Bool.xor_false,
      verdict,if_neg lt,if_neg eq]
  rfl

theorem report.unique {a b : Fin 3} (h : report x a) (g : report x b) : a=b := by
  have test (i j : Fin 3) : (∀ c : Fin 9, (code i).testBit c.val=(code j).testBit c.val) →
      i=j := by decide +revert +kernel
  exact test a b (fun c => (h c).symm.trans (g c))

end Rule30.Rotor.Front.Pair.Compass.Junction
