import Rule30.NandSweeps

/-!
A diagnostic replacement of a first write is still present
on its own ray at the second sweep, and changes that sweep.
The second result controls the third in exactly the same sense,
and the third controls the first sweep of the next cycle.
A separate one-site change tests the fresh command.
-/
namespace Rule30.NandPair.Sweep
open Pulse BlockReturn Packet
open Forward (put)
open Forward.Cert (edit edited)

variable {r s : Row} {a : Int} {t u v : Nat}

theorem persistent (h : Above (a+1) s r) (n : Nat) :
    (cell s n a ^^ cell r n a) = (s a ^^ r a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Pulse.tick,Pulse.tick,h.after n (a+1) (by omega),h.after n (a+2) (by omega)]
    rw [show ∀ x y z : Bool, ((x ^^ z) ^^ (y ^^ z)) = (x ^^ y) by decide]
    exact ih

/-- At tick t replace a single raw bit by d. At all times
after t the row follows only the Rule 30 update. -/
def replace (r : Row) (a : Int) (t : Nat) (d : Bool) (u : Nat) :=
  cell (put (cell r t) a d) (u-t)

theorem effect (r : Row) (a : Int) (d : Bool) (h : t ≤ u) :
    Above (a+1) (replace r a t d u) (cell r u) ∧
    replace r a t d u a = (d ^^ cell r t a ^^ cell r u a) := by
  have hi : Above (a+1) (put (cell r t) a d) (cell r t) :=
    fun i le => if_neg (by omega)
  have eq := persistent hi (u-t)
  have same := hi.after (u-t)
  rw [← Writeback.step_rows,Nat.add_sub_of_le h] at eq same
  rw [show put (cell r t) a d a = d by simp [put]] at eq
  exact ⟨same,(show ∀ x y z : Bool, (x ^^ y) = z → x = (z ^^ y) by decide) _ _ _ eq⟩

structure Feed (r : Row) (a : Int) (t u v : Nat) (c : Bool) : Prop where
  before : t < u
  during : u < v
  retained : cell r u a = cell r t a
  result : cell r v a = (cell r t a ^^ c)
  tested : ∀ d, replace r a t d u a = d ∧ replace r a t d v a = (d ^^ c)

theorem feed {c : Bool} (h : t < u) (l : u < v)
    (old : cell r u a = cell r t a)
    (out : cell r v a = (cell r t a ^^ c)) : Feed r a t u v c := by
  refine ⟨h,l,old,out,?_⟩
  intro d
  rw [(effect r a d (Nat.le_of_lt h)).2,(effect r a d (by omega : t ≤ v)).2,old,out]
  cases d <;> cases cell r t a <;> cases c <;> decide

variable {i n : Nat}

/-- Each result supplies a physical input to the following sweep.
This holds independently for every address in the growing prefix. -/
theorem reuse (p : Program) (s : Bool) (hi : i ≤ n) :
    let r := seed p s
    let a := left i
    let t := whenAt n 0 i
    let u := whenAt n 1 i
    let v := whenAt n 2 i
    let w := whenAt (n+1) 0 i
    Feed r a (t+160) (u+160) (u+179) (cell r (u+174) (a+3)) ∧
    Feed r a (u+179) (v+179) (v+180) (cell r (t+160) (right i)) ∧
    Feed r a (v+180) (w+155) (w+160) (!eval p s i) := by
  have h := cycle p s hi
  obtain ⟨_,_,u,_,v,r,c,d,w⟩ := h
  have a : whenAt n 0 i+180 < whenAt n 1 i := separated hi 0 i
  have b : whenAt n 1 i+180 < whenAt n 2 i := separated hi 1 i
  have e := expanded hi i
  have z := visit p s (Nat.le.step hi) 0
  dsimp only
  refine ⟨feed (by omega) (by omega) u v,feed (by omega) (by omega) r ?_,
    feed (by omega) (by omega) w ?_⟩
  · rw [d,c]
  rw [z.writes.1,← w,z.pair.old1]
  rfl

private theorem patch {j : Int} {d : Bool} {b : Nat}
    (h : Has r j 11 b) (e : Above (j+1) s r) (low : s j = d) :
    Has s j 11 (edit b 0 d) := by
  have a := edited h 0 d
  rw [Int.natCast_zero,Int.add_zero] at a
  intro k hk
  rw [a _ hk]
  by_cases eq : k=0
  · subst k;simp [put,low]
  rw [put,if_neg (by omega),e _ (by omega)]

/-- Replace the first write. Independently set the physical
control at the second sweep. Their XOR is written to the
original left address five ticks after the control change. -/
theorem crossed (p : Program) (s : Bool) (hi : i ≤ n) (d c : Bool) :
    let r := seed p s
    let a := left i
    let t := whenAt n 0 i + 160
    let u := whenAt n 1 i
    let v := replace r a t d (u+174)
    replace r a t d (u+160) a = d ∧
    v a = !d ∧ v (a+3) = !(p i).2 ∧
    cell (put v (a+3) c) 5 a = (d ^^ c) := by
  intro r a t u v
  have e : whenAt n 0 i+180 < whenAt n 1 i := separated hi 0 i
  have le : t ≤ u+174 := by unfold t u;omega
  have h := effect r a d le
  have f := visit p s hi 0
  have g := visit p s hi 1
  have low : v a = !d := by
    rw [show v=replace r a t d (u+174) by rfl,h.2]
    unfold r a t u
    rw [f.writes.1,g.controls.1]
    exact (show ∀ x y : Bool, (x ^^ y ^^ !y) = !x by decide) _ _
  have keep : v (a+3) = !(p i).2 := (h.1 _ (by omega)).trans g.controls.2
  have rd := ((reuse p s hi).1.tested d).1
  refine ⟨rd,low,keep,?_⟩
  have b := edited (patch g.window h.1 low) 3 c
  have out := b.after (m:=1) 5 (by decide) 0 (by decide)
  rw [Replay.change,Int.natCast_zero,Int.add_zero,Bool.not_not] at out
  exact out.symm

/-- Changing the first pass's stored data alone once changes
all future sampled states at this address. The mask reloads
with the same value regardless of the replacement. -/
theorem indefinite (p : Program) (s : Bool) (hi : i ≤ n) (d : Bool) :
    let r := seed p s
    let a := left i
    let t := clock i+160
    let u := whenAt n 1 i
    let v := whenAt n 2 i
    let w := whenAt (n+1) 0 i
    let changed := replace r a t d
    changed (u+160) a = d ∧
    changed (u+174) (a+3) = !(p i).2 ∧
    changed (u+179) a = (d ^^ !(p i).2) ∧
    changed (v+179) a = (d ^^ !(p i).2) ∧
    changed (v+180) a = (d ^^ !eval p s i) ∧
    changed (w+160) a = d := by
  intro r a t u v w changed
  have l : clock i ≤ u := by unfold u whenAt;omega
  have g : clock i ≤ v := by unfold v whenAt;omega
  have k : clock i ≤ w := by unfold w whenAt;omega
  have c : changed (u+174) (a+3) = !(p i).2 :=
    ((effect r a d (by unfold t;omega : t ≤ u+174)).1 _ (by omega)).trans
      (visit p s hi 1).controls.2
  refine ⟨?_,c,?_,?_,?_,?_⟩
  all_goals
    unfold changed
    rw [(effect _ _ _ (by unfold t;omega)).2]
    unfold r a t
    rw [(initial p s i).writes.1]
  · unfold u;rw [(visit p s hi 1).writes.1];simp
  · unfold u;rw [(visit p s hi 1).later,two];simp [Bool.xor_assoc]
  · unfold v;rw [(visit p s hi 2).later,two];simp [Bool.xor_assoc]
  · unfold v;rw [(visit p s hi 2).restored,one]
    cases d <;> cases (p i).1 <;> cases eval p s i <;> decide
  unfold w;rw [(visit p s (Nat.le.step hi) 0).writes.1];simp

end Rule30.NandPair.Sweep
