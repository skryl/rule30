import Rule30.JunctionOutcome
import Rule30.Cascade

/-!
Read the answer of the stationary detector without a clock or an
operand. In the anchored input, the left half and right half are
independent encodings. Even an arbitrary bounded summary of the
left half cannot reproduce the equality bit on all such pairs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Junction

/-- A first occurrence, followed by four ticks and a single fixed read. -/
def result (x : Row) (v : Bool) := ∃ t : Nat,
  stop (run x t) ∧ (∀ s<t, ¬stop (run x s)) ∧ run x (t+4) 3=v

theorem result.unique {x : Row} {v w : Bool} (a : result x v) (b : result x w) :
    v=w := by
  obtain ⟨s,h,u,r⟩ := a
  obtain ⟨t,g,d,e⟩ := b
  have z : s=t := by
    have p : ¬s<t := fun lt => d s lt h
    have q : ¬t<s := fun lt => u t lt g
    omega
  subst t
  exact r.symm.trans e

theorem decides (k n : Nat) : result (input k n) (decide (k=n)) := by
  obtain ⟨early,found,out⟩ := junction k n
  exact ⟨_,⟨_,(found _).2 rfl⟩,early,out⟩

theorem accepts (k n : Nat) : result (input k n) true ↔ k=n := by
  constructor
  · intro h
    exact of_decide_eq_true ((decides k n).unique h)
  intro e
  simpa [e] using decides k n

/-- The left symbol repeats a 4,141-cell stock block. The right
symbol repeats a 606-cell stock block. A fixed flip and a fixed
31-site head cap the two ends. The origin is their internal cut. -/
def leftData (k : Nat) : List Bool :=
  List.ofFn fun i : Fin (4141*k+1) => input k 0 (leftSite k+i.val)

def rightData (n : Nat) : List Bool :=
  List.ofFn fun i : Fin (606*n+31) => input 0 n i.val

theorem halves (k n : Nat) :
    (List.ofFn fun i : Fin (4141*k+1) => input k n (leftSite k+i.val))=leftData k ∧
    (List.ofFn fun i : Fin (606*n+31) => input k n i.val)=rightData n := by
  constructor
  · unfold leftData
    apply congrArg List.ofFn
    funext i
    have z : leftSite k+i.val<0 := by unfold leftSite;omega
    simp [input,westRow,show ¬606*(n:Int)≤leftSite k+i.val by omega,
      show ¬0≤leftSite k+i.val by omega]
  · unfold rightData
    apply congrArg List.ofFn
    funext i
    rw [input,input,if_neg (by unfold leftSite;omega),if_neg (by unfold leftSite;omega)]

/-- For m states, an error already occurs with both lengths at most m.
The summary may examine the entire left input at once, and decoding
may use unrestricted computation on the right input. -/
theorem unbounded (m : Nat) (save : List Bool → Fin m) (read : Fin m → List Bool → Bool) :
    ∃ k n : Nat, k≤n ∧ n≤m ∧ ¬result (input k n) (read (save (leftData k)) (rightData n)) := by
  obtain ⟨i,j,lt,bound,e⟩ := Cascade.duplicate m
    (fun i => (save (leftData i)).val) (fun i => (save (leftData i)).isLt)
  have eq : save (leftData i)=save (leftData j) := Fin.ext e
  by_cases correct : result (input j j) (read (save (leftData j)) (rightData j))
  · refine ⟨i,j,by omega,bound,?_⟩
    rw [eq,correct.unique (decides j j),decide_eq_true rfl,accepts]
    omega
  exact ⟨j,j,Nat.le_refl _,bound,correct⟩

/-- In particular, a deterministic finite automaton scanning the input
once from the left fails even if it has a special separator transition. -/
theorem noDFA (m : Nat) (start : Fin m) (step : Fin m → Bool → Fin m)
    (separator : Fin m → Fin m) (finish : Fin m → Bool) :
    ∃ k n : Nat, k≤n ∧ n≤m ∧ ¬result (input k n)
      (finish ((rightData n).foldl step (separator ((leftData k).foldl step start)))) :=
  unbounded m (fun l => l.foldl step start)
    (fun q r => finish (r.foldl step (separator q)))

end Rule30.Rotor.Front.Pair.Compass.Junction
