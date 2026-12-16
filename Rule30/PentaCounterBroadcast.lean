import Rule30.PentaCounterLocal

/-! Each test rotates the prefix through the central marker. That
marker now ends the tape with the answer. The next cycle uses the
answer throughout both counters and restores their original order. -/
namespace Rule30.Penta.Counter
set_option Elab.async false
open Symbol
variable {Q : Type} {p : Program Q} {i j k : Q} {r : Bool}

def stage (i : Q) (r : Bool) (m n : Nat) :=
  changed i r true m ++ block (pending i (!r)) n ++
  changed i r false m ++ [answer i (zero m)]

theorem stage_ne (i : Q) (r : Bool) (m n : Nat) : stage i r m n ≠ [] := by
  simp [stage]

theorem testX (h : p i = .decX j k) (m n : Nat) :
    Cycle (controller p) (input ⟨i,m,n⟩) (stage i false m n) := by
  have t : Testing p i false := fun _ => by rw [rule,h]; rfl
  have y : ∀ c, rule p (current i true c) = keep (pending i true c) false :=
    fun _ => by rw [rule,h]; rfl
  have e := Cycle.plain (t.front m) ((t.back m).append (keepBlock y false n))
  simpa only [input,stage,split i false,List.append_assoc,Bool.not_false] using e

theorem testY (h : p i = .decY j k) (m n : Nat) :
    Cycle (controller p) (input ⟨i,m,n⟩) (stage i true n m) := by
  have x : ∀ c, rule p (current i false c) = keep (pending i false c) true :=
    fun _ => by rw [rule,h]; rfl
  have t : Testing p i true := fun _ => by rw [rule,h]; rfl
  have e := Cycle.plain ((keepBlock x false m).append (t.front n)) (t.back n)
  simpa only [input,stage,split i true,List.append_assoc,Bool.not_true] using e

def next (p : Program Q) (i : Q) (n : Nat) := dest i (zero n) (p i)

theorem relabel (p : Program Q) (i : Q) (r : Bool) (n : Nat) (c : Cell) :
    Scan (controller p) (if r == target (p i) then turnBack c else !target (p i))
      (zero n) [pending i r c] (zero n) [current (next p i n) r c] :=
  freeScan (g:=fun z => [current (dest i z (p i)) r c]) rfl _

theorem other (h : target (p i)=r) (m n : Nat) :
    Scan (controller p) (!r) (zero m) (block (pending i (!r)) n) (zero m)
      (block (current (next p i m) (!r)) n) := by
  apply Copies.all
  intro c
  have z := relabel p i (!r) m c
  rw [h] at z
  cases r <;> exact z

theorem active (h : target (p i)=r) (b : Bool) (m : Nat) :
    Scan (controller p) b (zero m) (changed i r b m) (zero m)
      (wing (current (next p i m) r) b (m-1)) := by
  have a (x : List Letter) :
      Scan (controller p) b (zero m) (run (pending i r) b x) (zero m)
        (run (current (next p i m) r) b x) := by
    induction x with
    | nil => exact .nil _
    | cons d x ih =>
      have t := relabel p i r m (.value b d)
      simp only [h,beq_self_eq_true,if_true,turnBack] at t
      exact t.append ih
  exact a _

theorem answerRule (p : Program Q) (i : Q) (m : Nat) :
    let a := answer i (zero m)
    (controller p).last a = true ∧ (controller p).ok (zero m) a = true ∧
      (controller p).output (zero m) a = middle (current (next p i m) (target (p i))) := by
  exact ⟨rfl, by simp [controller,rule,Rule.ok], rfl⟩

theorem broadcastX (h : target (p i)=false) (m n : Nat) :
    Cycle (controller p) (stage i false m n) (input ⟨next p i m,m-1,n⟩) := by
  obtain ⟨a,b,d⟩ := answerRule p i m
  have t := Cycle.global ((active h true m).append (other h m n)) (active h false m) a b
  rw [d,h] at t
  simpa only [input,stage,block,List.append_assoc,Bool.not_false] using t

theorem broadcastY (h : target (p i)=true) (m n : Nat) :
    Cycle (controller p) (stage i true n m) (input ⟨next p i n,m,n-1⟩) := by
  obtain ⟨a,b,d⟩ := answerRule p i n
  have t := Cycle.global (active h true n) ((other h n m).append (active h false n)) a b
  rw [d,h] at t
  simpa only [input,stage,block,List.append_assoc,Bool.not_true] using t

end Rule30.Penta.Counter
