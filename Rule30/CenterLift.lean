import Rule30.CenterEdge

/-!
Spatial periods under two inverse Rule 30 steps. A period divisible by
three grows by at most a factor two, with a linear margin on finite
intervals. The proof compares three copies of a nine-state inverse
scanner. A rank can stay unchanged under a three-bit scan, but cannot
stay positive and unchanged when one whole period has been scanned.
-/

namespace Rule30.Center.Lift

/-- A pair `a,b` needs only three values. Its leading bit and its OR
suffice for the inverse scan. -/
private def pair (a b : Bool) : Nat :=
  if a then 2 else b.toNat

private def state (x : Row) (j : Int) :=
  pair (step x (j+1)) (step x (j+2)) + 3 * pair (x j) (x (j+1))

private def move (s : Nat) (c : Bool) : Nat :=
  let u := c ^^ decide (s%3 ≠ 0)
  let v := u ^^ decide (s/3 ≠ 0)
  pair u (decide (s%3 = 2)) + 3 * pair v (decide (s/3 = 2))

/-- Four bits per ordered triple. Repeated entries have rank zero. -/
private def ranks : Nat := 0x6126556080485482046016116046306456085480585076176076059159806083488480007227547000000000800875855207027547106106116805870855809819089607616606805875850070576572900954a54000000000570076573950904a54860660661570577071970974904460461460036016336106026556480085482000000000646006456485080585276076076259059806482088480037207547106106336870805855247007547000000000875800855529509089627606606875805850076570575904950a54860860663577070575954900a54000000000977970074974970904862860660076376076606636056480485083276076076626606056485480085000000000659656006882885080047377507606636606860865805247077507626606606875870805547547007000000000885885800071576570904954a50160464460573076570954904a50962660660572577070979979900000000000

private def level (a b c : Nat) : Nat :=
  (ranks >>> (4*(a+9*b+81*c))) % 16

private def move3 (s : Nat) (u v w : Bool) := move (move (move s u) v) w

set_option maxHeartbeats 5000000 in
private theorem lower : ∀ a b c : Fin 9, ∀ u v w : Bool,
    level (move3 a.val u v w) (move3 b.val u v w) (move3 c.val u v w) ≤
    level a.val b.val c.val := by
  decide +kernel

set_option maxHeartbeats 5000000 in
private theorem unequal : ∀ a b c d : Fin 9,
    0 < level a.val b.val c.val →
      level a.val b.val c.val ≠ level b.val c.val d.val := by
  decide +kernel

private theorem summary : ∀ a b c : Fin 9,
    level a.val b.val c.val ≤ 10 ∧
    (level a.val b.val c.val = 0 → a.val=b.val ∨ a.val=c.val ∨ b.val=c.val) := by
  decide +kernel

variable {x : Row} {a b j : Int} {p : Nat}

private theorem small (x : Row) (j : Int) : state x j < 9 := by
  have lt (a b : Bool) : pair a b < 3 := by cases a <;> cases b <;> decide
  unfold state
  have := lt (step x (j+1)) (step x (j+2))
  have := lt (x j) (x (j+1))
  omega

private theorem read (x : Row) (j : Int) : x j = decide (6 ≤ state x j) := by
  unfold state
  cases step x (j+1) <;> cases step x (j+2) <;> cases x j <;> cases x (j+1) <;> decide

private theorem prev (x : Row) (j : Int) :
    state x (j-1) = move (state x j) (run x 2 (j+1)) := by
  have rec (a b c d u v : Bool)
      (e : u = localRule v c d) :
      pair u a + 3*pair v c = move (pair a b + 3*pair c d) (localRule u a b) := by
    subst u
    cases a <;> cases b <;> cases c <;> cases d <;> cases v <;> decide
  simp only [state,run,Int.add_sub_cancel,Int.sub_add_cancel,
    show j-1+2=j+1 by omega,show j+1+1=j+2 by omega]
  rw [show step (step x) (j+1) = localRule (step x j) (step x (j+1)) (step x (j+2)) by
    unfold step
    rw [Int.add_sub_cancel,show j+1+1=j+2 by omega]]
  exact rec _ _ _ _ _ _ rfl

private def height (x : Row) (p : Nat) (j : Int) :=
  level (state x j) (state x (j+p)) (state x (j+p+p))

private theorem block (x : Row) (j : Int) :
    state x j = move3 (state x (j+3))
      (run x 2 (j+4)) (run x 2 (j+3)) (run x 2 (j+2)) := by
  have e (k : Int) : state x k = move (state x (k+1)) (run x 2 (k+2)) := by
    rw [← Int.add_sub_cancel k 1,prev,Int.add_sub_cancel,show k+1+1=k+2 by omega]
  rw [e j,e (j+1),show j+1+1=j+2 by omega,e (j+2),
    show j+1+2=j+3 by omega,show j+2+1=j+3 by omega,show j+2+2=j+4 by omega]
  rfl

private theorem three (h : Spatial (run x 2) a b p) (lo : a ≤ j+2)
    (hi : j+4+p ≤ b) : height x p j ≤ height x p (j+3) := by
  have eq (k : Int) (lk : 2 ≤ k) (rk : k ≤ 4) :
      run x 2 (j+p+k) = run x 2 (j+k) ∧ run x 2 (j+p+p+k) = run x 2 (j+k) := by
    rw [show j+p+k=j+k+p by omega,show j+p+p+k=j+k+p+p by omega,
      ← h (j+k+p) (by omega) (by omega), ← h (j+k) (by omega) (by omega)]
    exact ⟨rfl,rfl⟩
  unfold height
  rw [block x j,block x (j+p),block x (j+p+p),
    (eq 2 (by decide) (by decide)).1,(eq 2 (by decide) (by decide)).2,
    (eq 3 (by decide) (by decide)).1,(eq 3 (by decide) (by decide)).2,
    (eq 4 (by decide) (by decide)).1,(eq 4 (by decide) (by decide)).2,
    show j+p+3=j+3+p by omega,show j+p+p+3=j+3+p+p by omega]
  exact lower ⟨_,small _ _⟩ ⟨_,small _ _⟩ ⟨_,small _ _⟩ _ _ _

private theorem scan (h : Spatial (run x 2) a b p) (lo : a ≤ j+2)
    {n : Nat} (hi : j+3*n+p+1 ≤ b) : height x p j ≤ height x p (j+3*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply Nat.le_trans (ih (by omega))
    rw [show j+3*↑(n+1)=j+3*n+3 by omega]
    exact three h (by omega) (by omega)

private theorem follow (j k : Int) (u : Nat)
    (same : state x (j+u) = state x (k+u))
    (along : ∀ d < u, run x 2 (j+d+2) = run x 2 (k+d+2)) :
    state x j = state x k := by
  induction u with
  | zero => simpa using same
  | succ u ih =>
    apply ih _ (fun d hd => along d (by omega))
    have r (z : Int) : state x (z+u) = move (state x (z+↑(u+1))) (run x 2 (z+u+2)) := by
      have w := prev x (z+↑(u+1))
      rwa [show z+↑(u+1)-1=z+u by omega,show z+↑(u+1)+1=z+u+2 by omega] at w
    rw [r j,r k,same,along u (by omega)]


private theorem coalesce (h : Spatial (run x 2) a b p) (triple : 3 ∣ p)
    (lo : a ≤ j+2) (hi : j+12*p+2 ≤ b) : height x p (j+p) = 0 := by
  have jump (z : Int) (l : a ≤ z+2) (r : z+p+p+1 ≤ b)
      (pos : 0 < height x p z) : height x p z < height x p (z+p) := by
    apply Nat.lt_of_le_of_ne
    · obtain ⟨k,hk⟩ := triple
      have h' : (p:Int) = 3*k := by omega
      simpa only [← h'] using scan (j:=z) h l (n:=k) (by omega)
    · exact unequal ⟨_,small x z⟩ ⟨_,small x (z+p)⟩ ⟨_,small x (z+p+p)⟩
        ⟨_,small x (z+p+p+p)⟩ pos
  by_cases z : height x p (j+p) = 0
  · exact z
  have count (k : Nat) (lim : k ≤ 10) :
      k < height x p (j+p+↑(p*k)) := by
    induction k with
    | zero => simpa using Nat.pos_of_ne_zero z
    | succ k ih =>
      have old := ih (by omega)
      have lim' := Nat.mul_le_mul_left p (show k ≤ 9 by omega)
      rw [Nat.mul_succ,show j+p+↑(p*k+p)=j+p+↑(p*k)+p by omega]
      exact Nat.lt_of_le_of_lt old (jump _ (by omega) (by omega) (by omega))
  let u := j+p+↑(p*10)
  have bound : height x p u ≤ 10 :=
    (summary ⟨_,small x u⟩ ⟨_,small x (u+p)⟩ ⟨_,small x (u+p+p)⟩).1
  exact False.elim ((Nat.not_lt.mpr bound) (count 10 (by decide)))

/-- Two inverse steps cost a factor of at most two in a spatial
period divisible by three. The additional right margin is linear. -/
theorem two (triple : 3 ∣ p)
    (h : Spatial (run x 2) (a+2) (b+12*p+2) p) : Spatial x a b (2*p) := by
  intro j lo hi
  have z := coalesce (j:=j) h triple (by omega) (by omega)
  have cases := (summary ⟨_,small x (j+p)⟩ ⟨_,small x (j+p+p)⟩ ⟨_,small x (j+p+p+p)⟩).2 z
  have one (u : Int) (l : j ≤ u) (r : u ≤ j+p)
      (same : state x (u+p) = state x (u+p+p)) : state x u = state x (u+p) := by
    apply follow _ _ p same
    intro d hd
    rw [show u+p+d+2=u+d+2+p by omega]
    exact h _ (by omega) (by omega)
  have states : state x j = state x (j+p+p) := by
    rcases cases with e|e|e
    · exact (one _ (by omega) (by omega) e).trans e
    · apply follow _ _ p e
      intro d hd
      rw [show j+p+p+d+2=j+d+2+p+p by omega]
      exact (h _ (by omega) (by omega)).trans (h _ (by omega) (by omega))
    · have f := one (j+p) (by omega) (by omega) e
      exact (one _ (by omega) (by omega) f).trans f
  rw [show j+↑(2*p)=j+p+p by omega,read x j,read x (j+p+p),states]

/-- For a spatial period p we lose at most this multiple when
pulling the pattern back by n pairs of ticks. -/
def factor (n : Nat) := 3 * 2^n

theorem factor_pos (n : Nat) : 0 < factor n :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

private theorem next_factor (n : Nat) : factor (n+1) = 2 * factor n := by
  unfold factor
  rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_left_comm 3 2]

/-- Pull a spatial period back through an arbitrary even number of
ticks. Both the period and the required additional margin grow at
rate at most √2 per tick. -/
theorem even (n : Nat)
    (h : Spatial (run x (2*n)) (a+↑(2*n)) (b+↑(2*n)+12*↑(factor n*p)) p) :
    Spatial x a b (factor n*p) := by
  induction n generalizing x a b with
  | zero =>
    have eq : factor 0*p = 3*p := rfl
    rw [eq] at h ⊢
    intro j lo hi
    rw [show j+↑(3*p)=j+p+p+p by omega]
    exact (h j (by omega) (by omega)).trans ((h (j+p) (by omega) (by omega)).trans
      (h (j+p+p) (by omega) (by omega)))
  | succ n ih =>
    rw [next_factor,Nat.mul_assoc] at h ⊢
    apply two (by unfold factor; rw [Nat.mul_assoc]; exact ⟨_,rfl⟩)
    apply ih
    rw [← run_add,show 2+2*n=2*(n+1) by omega,
      show a+2+↑(2*n)=a+↑(2*(n+1)) by omega,
      show b+12*↑(factor n*p)+2+↑(2*n)+12*↑(factor n*p) =
        b+↑(2*(n+1))+12*↑(2*(factor n*p)) by omega]
    exact h

/-- A blank interval at time t forces an explicit spatial period in
the initial row. -/
theorem blank {t : Nat}
    (off : ∀ j, a+t ≤ j → j ≤ b+t+12*↑(factor ((t+1)/2))+3 → run x t j = false) :
    Spatial x a b (factor ((t+1)/2)) := by
  let n := (t+1)/2
  have off' (j : Int) (lo : a+↑(2*n) ≤ j) (hi : j ≤ b+↑(2*n)+12*↑(factor n)+1) :
      run x (2*n) j = false := by
    change ∀ j, a+t ≤ j → j ≤ b+t+12*↑(factor n)+3 → _ at off
    have pair : 2*n = t ∨ 2*n=t+1 := by unfold n; omega
    rcases pair with e|e
    · rw [e]; exact off _ (by omega) (by omega)
    rw [e,run,step,off _ (by omega) (by omega),off j (by omega) (by omega),
      off _ (by omega) (by omega)]
    rfl
  have out : Spatial (run x (2*n)) (a+↑(2*n)) (b+↑(2*n)+12*↑(factor n*1)) 1 := by
    rw [Nat.mul_one]
    intro j lo hi
    rw [off' j lo (by omega),off' (j+↑(1:Nat)) (by omega) (by omega)]
  simpa using even (x:=x) (a:=a) (b:=b) (p:=1) n out

/-- Global version. A spatial period divisible by three can at most
double when tracing two ticks backward, in every preimage. -/
theorem global_two (triple : 3 ∣ p)
    (per : ∀ j, run x 2 j = run x 2 (j+p)) (j : Int) :
    x j = x (j+↑(2*p)) :=
  two (a:=j) (b:=j) (x:=x) triple (fun j _ _ => per j) j (by omega) (by omega)

/-- In particular, all preimages at depth 2n of a spatially
p-periodic row have the common spatial period 3·2ⁿ·p. -/
theorem global_even (n : Nat)
    (per : ∀ j, run x (2*n) j = run x (2*n) (j+p)) (j : Int) :
    x j = x (j+↑(factor n*p)) :=
  even (a:=j) (b:=j) (x:=x) n (fun j _ _ => per j) j (by omega) (by omega)

end Rule30.Center.Lift
