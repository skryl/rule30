import Rule30.MiniSupport

/-!
Physical event times and sites for all records and every later gate.
The 28-tick schedule moves twelve sites left each time.
-/
namespace Rule30.Diagonal.Packets.Mini

structure Event (r : Row) (t : Nat) (j : Int) (x : Bool) (op : Bool × Bool) (z : Bool) : Prop where
  input : run r t j = x
  control : run r (t+1) (j-2) = op.1
  encoded : run r (t+7) (j-7) = (op.2 ^^ op.1)
  old : run r (t+9) (j-5) = op.2
  written : run r (t+10) (j-4) = z
  linked : run r (t+28) (j-12) = z

structure Trail (v : Scans) (s n : Nat) (xs : Records) (x : Bool) : Prop where
  input : Point (v s) n xs x
  future : ∀ k, v (s+k) = powers (v s) k

variable {v : Scans} {r : Row} {n s m : Nat} {xs : Records} {x b d : Bool}

theorem Trail.reaches (h : Trail v s n xs x) (k : Nat) :
    Point (v (s+8*k)) (n+20*k) (xs.drop k) (eval xs x k) := by
  induction k with
  | zero => rw [List.drop_zero];exact h.input
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc,drop_step,eval]
    have f := ih.next
    rw [h.future,← Sweep.powers_add,← h.future,← Nat.add_assoc] at f
    exact f

private theorem relabel {t u : Nat} {i j : Int} {x : Bool}
    (h : run r t i = x) (e : t=u) (f : i=j) : run r u j = x := by
  subst u j;exact h

theorem Trail.observe (h : Trail v s n xs x) {t : Nat} {j : Int}
    (raw : ∀ a b : Nat, v (s+a) (n+b) =
      (run r (t+a+b) (j+a-b-1),run r (t+a+b) (j+a-b))) (k : Nat) :
    Event r (t+28*k) (j-12*k) (eval xs x k) (current (xs.drop k)) (eval xs x (k+1)) := by
  have f := (h.reaches k).operation
  have a := congrArg Prod.snd f.before.1
  have b := f.before.2.1
  have c := f.before.2.2
  have d := congrArg Prod.snd f.ready
  have e := congrArg Prod.snd f.update.here
  have g := congrArg Prod.snd (h.reaches (k+1)).here
  rw [raised_bit] at e
  rw [h.future,← Sweep.powers_add,← h.future] at d e
  simp only [Nat.add_assoc,raw] at a b c d e g
  exact ⟨relabel a (by omega) (by omega),relabel b (by omega) (by omega),
    relabel c (by omega) (by omega),relabel d (by omega) (by omega),
    relabel e (by omega) (by omega),relabel g (by omega) (by omega)⟩

theorem events (xs : Records) (x : Bool) (k : Nat) :
    Event (row xs x) (28*k) (-2-12*k) (eval xs x k) (current (xs.drop k))
      (eval xs x (k+1)) := by
  have a := orbit xs x 0
  rw [List.drop_zero] at a
  have h : Trail (pairAt (initial xs x)) 0 2 xs x := ⟨a,Sweep.orbit (blank _ _) _⟩
  have e := h.observe (r:=row xs x) (t:=0) (j:=-2) (by
    intro u w
    rw [Sweep.physical,row,← run_add]
    congr 2 <;> omega) k
  simpa only [Nat.zero_add] using e

theorem flips (xs : Records) (x : Bool) (k : Nat) (le : xs.length≤k) :
    eval xs x (k+1) = !eval xs x k := by
  rw [eval,List.drop_eq_nil_of_le le]
  cases eval xs x k <;> rfl

theorem line (xs : Records) (x : Bool) (k : Nat) (le : xs.length≤k) :
    let t := 28*k
    let j := -2-12*(k:Int)
    run (row xs x) (t+10) (j-4) = !run (row xs x) t j ∧
    run (row xs x) (t+28) (j-12) = run (row xs x) (t+10) (j-4) := by
  have h := events xs x k
  dsimp only
  rw [h.input,h.written,h.linked,flips _ _ _ le]
  exact ⟨rfl,rfl⟩

end Rule30.Diagonal.Packets.Mini
