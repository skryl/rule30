import Rule30.NorDirectory

/-!
Changing a single computed NOR answer suffices to alter the
destination at every later instruction on the alternating tail.
For general programs there is an exact criterion. The difference
survives exactly the gates that distinguish their two operands.
-/
namespace Rule30.NorPacket
open Forward

def delay (second : Bool) := if second then 275 else 302

/-- A single change at the instant of the chosen NOR answer. -/
def change (r : Row) (j : Int) (second z : Bool) :=
  if second then put (run r 37) (j-18) z else put (run r 10) (j-4) z

theorem resume {r : Row} {j : Int} {x : Bool} {w : Nat → Op}
    (h : Ready r j x w) (which z : Bool) :
    Ready (run (change r j which z) (delay which)) (j-144)
      (act (w 0) z) (fun k => w (k+1)) := by
  cases which with
  | false =>
    have t := complete h z z
    rw [unchanged37 h,← run_add] at t
    exact t
  | true =>
    have t := complete h x z
    rw [at37,unchanged10 h,← run_add] at t
    exact t

def rest (p : Program) (k : Nat) : Program := fun i => p (i+k)

theorem restart (p : Program) (s : Bool) (k : Nat) (which z : Bool) (m : Nat) :
    let r := change (run (seed p s) (clock k)) (index k) which z
    Ready (run r (delay which+312*m)) (index (k+1+m))
      (eval (rest p k) z (m+1)) (compile (rest p (k+1+m))) := by
  let q := rest p k
  let nextProgram : Program := rest p (k+1)
  have h := execution p (initialized p s) k
  rw [show 0-144*(k:Int)=index k by unfold index;omega] at h
  have h' := resume h which z
  rw [Nat.zero_add,compile] at h'
  simp only [table] at h'
  have next_eq : (fun i => compile p (i+1+k)) = compile nextProgram := by
    funext i
    simp only [compile,nextProgram,rest,show i+1+k=i+(k+1) by omega]
  rw [next_eq] at h'
  have follow := execution nextProgram h' m
  have tail : (fun i => compile nextProgram (i+m)) = compile (rest p (k+1+m)) := by
    funext i
    simp only [compile,nextProgram,rest,show i+m+(k+1)=i+(k+1+m) by omega]
  have answer : eval nextProgram (value (p k).1 z (p k).2) m = eval q z (m+1) := by
    clear follow tail
    induction m with
    | zero => simp [q,rest,eval]
    | succ m ih =>
      rw [eval]
      conv => rhs; rw [eval]
      rw [ih]
      simp only [q,nextProgram,rest,show m+1+k=m+(k+1) by omega]
  rw [← run_add,show index k-144-144*(m:Int)=index (k+1+m) by unfold index;omega,
    tail,answer] at follow
  exact follow

/-- A gate is sensitive when its external argument still lets the
incoming bit influence the selected output. -/
def sensitive (p : Program) (k : Nat) :=
  value (p k).1 false (p k).2 ≠ value (p k).1 true (p k).2

theorem distinguish (p : Program) (x : Bool) (k : Nat) :
    eval p x k ≠ eval p (!x) k ↔ ∀ i < k, sensitive p i := by
  induction k with
  | zero => cases x <;> simp [eval]
  | succ k ih =>
    have split : (∀ i < k+1, sensitive p i) ↔
        (∀ i < k, sensitive p i) ∧ sensitive p k := by
      constructor
      · exact fun h => ⟨fun _ hi => h _ (by omega),h _ (by omega)⟩
      rintro ⟨h,now⟩ i hi
      by_cases e : i=k
      · rw [e];exact now
      exact h i (by omega)
    rw [split,← ih,eval,eval]
    exact (show ∀ (f : Bool → Bool) (a b : Bool),
      f a ≠ f b ↔ a ≠ b ∧ f false ≠ f true by
        intro f a b;cases a <;> cases b <;> simp [ne_comm])
      (fun t => value (p k).1 t (p k).2) _ _

theorem actual_resume (p : Program) (s : Bool) (k m : Nat) :
    eval (rest p k) (eval p s k) m = eval p s (k+m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [eval,ih,← Nat.add_assoc,eval]
    simp [rest,Nat.add_comm m k]

/-- In a single copy change only the first or the second NOR
answer. After that the row evolves without further edits. Every
later selector and both of its targets are characterized exactly. -/
theorem influence (p : Program) (s : Bool) (k : Nat) (which : Bool) (m : Nat) :
    let r := change (run (seed p s) (clock k)) (index k) which (!eval p s k)
    let d := delay which+312*m
    let j := index (k+1+m)
    let v := run r d j
    NorSweep.Gate (run r (d+9)) (j-4) (!v) false ∧
    NorSweep.Gate (run r (d+36)) (j-18) (!v) false ∧
    (v ≠ eval p s (k+1+m) ↔ ∀ i < m+1, sensitive p (i+k)) := by
  have h := restart p s k which (!eval p s k) m
  dsimp only at h
  obtain ⟨_,_,g,_,a,_,_⟩ := autonomous h
  rw [← run_add] at g a
  dsimp only
  rw [Forward.read h]
  refine ⟨g,a,?_⟩
  have z := distinguish (rest p k) (eval p s k) (m+1)
  rw [actual_resume,show k+(m+1)=k+1+m by omega,ne_comm] at z
  exact z

/-- A flip at either answer exchanges the two destinations
forever when the following packets are all NOT. -/
theorem forever (xs : List (Forward.Gate × Bool)) (s which : Bool)
    (k m : Nat) (late : xs.length ≤ k) :
    let p := alternating xs
    let r := change (run (seed p s) (clock k)) (index k) which (!eval p s k)
    let d := delay which+312*m
    let j := index (k+1+m)
    let v := eval p s (k+1+m)
    NorSweep.Gate (run r (d+9)) (j-4) v false ∧
    NorSweep.Gate (run r (d+36)) (j-18) v false := by
  obtain ⟨g,a,e⟩ := influence (alternating xs) s k which m
  have ne := e.mpr (fun i _ => by
    rw [sensitive,alternating,List.getElem?_eq_none (by omega : xs.length ≤ i+k)]
    decide)
  have eq := (show ∀ a b : Bool, a ≠ b → (!a)=b by decide) _ _ ne
  rw [eq] at g a
  exact ⟨g,a⟩

end Rule30.NorPacket
