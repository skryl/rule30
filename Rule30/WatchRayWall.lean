import Rule30.WatchRayCompare

/-!
The inverse rightward scan also uses the period-155 wall. Each step
consumes one cell of the available margin. A pair of inverse steps
needs 184 new cells.
-/
namespace Rule30.Watched.Control.Motion.Vault.Ray

open FeedRail

private def altered (p : Rail) (x : Nat) : Rail := fun i =>
  if i=0 then slide p x 1 ^^ slide p x 0 else p (i+1)

private theorem via_shove (p : Rail) (x : Nat) :
    slide p x=shove (altered p x) (slide p x 0) := by
  have e (i : Nat) : pairs (altered p x) (slide p x 0,false) (i+1)=
      pairs p (x.testBit 0,x.testBit 1) (i+2) := by
    induction i with
    | zero =>
      change ((localRule (slide p x 1 ^^ slide p x 0) (slide p x 0) false),slide p x 0)=
        (slide p x 1,slide p x 0)
      cases slide p x 1 <;> cases slide p x 0 <;> rfl
    | succ i ih =>
      exact congrArg (push (p (i+2))) ih
  funext i
  cases i with
  | zero => rfl
  | succ i => exact congrArg Prod.fst (e i).symm

theorem wall_step {p : Rail} {a : Nat} {b : Bool} (h : Tail p a b)
    (g : 1<a) (x : Nat) :
    Tail (slide p x) ((if b then 30 else 154)+a) (!b) := by
  have f : Tail (altered p x) (a-1) b := by
    intro i
    rw [altered,if_neg (by omega),show i+(a-1)+1=i+a by omega]
    exact h i
  rw [via_shove,show (if b then 30 else 154)+a=(if b then 31 else 155)+(a-1) by
    cases b <;> simp <;> omega]
  exact f.shove _

def added (n : Nat) := 184*(n/2)+30*(n%2)

theorem wall {p : Rail} {a : Nat} (n : Nat) (h : Tail p a (decide (n%2=1)))
    (g : 1<a) (x : Nat) :
    Ground (wire x n p) (added n+a) := by
  induction n generalizing p a with
  | zero =>
    rw [wire,show added 0=0 from rfl,Nat.zero_add]
    exact h
  | succ n ih =>
    let b := decide ((n+1)%2=1)
    have v := wall_step h g (walk x n)
    change Tail _ ((if b then 30 else 154)+a) (!b) at v
    have f : (!b)=decide (n%2=1) := by
      by_cases k : n%2=1
      · simp [b,k,show (n+1)%2=0 by omega]
      simp [b,k,show (n+1)%2=1 by omega]
    rw [f] at v
    rw [wire,show added (n+1)+a=added n+((if b then 30 else 154)+a) by
      unfold added b
      split <;> rename_i e <;> simp at e <;> omega]
    exact ih v (by split <;> omega)

theorem left_wall {p : Rail} {a : Nat} (n : Nat) (b : Bool) (fs : List Duet.Map)
    (h : Ground p a) (g : 1<a) (x : Nat) :
    Ground (wire x n (compile (unit n b fs) p)) (added n+(reach (unit n b fs)+a)) := by
  have f := tail h (unit n b fs)
  rw [parity,show decide (time (unit n b fs)%2=1)=decide (n%2=1) by
    have c := (size n b fs).2.2
    simp only [decide_eq_decide]
    omega] at f
  exact wall _ f (by omega) _

end Rule30.Watched.Control.Motion.Vault.Ray
