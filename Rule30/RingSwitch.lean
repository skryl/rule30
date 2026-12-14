import Rule30.RingBank

/-!
A two-site instruction with a single variable operand. At the same
two sites, 10 passes, 00 sets and 11 inverts. Inserting one variable
at either site therefore selects an OR or XOR with the previous state.
-/
namespace Rule30.RingScan

structure Op where
  toggle : Bool
  operand : Bool
  deriving Repr, DecidableEq

abbrev Code := Nat → Op

def Op.left (z : Op) := z.toggle || !z.operand
def Op.right (z : Op) := z.toggle && z.operand
def Op.doIt (z : Op) (b : Bool) :=
  if z.toggle then b ^^ z.operand else b || z.operand

def fold (c : Code) : Nat → Bool
  | 0 => false
  | k+1 => (c k).doIt (fold c k)

def write (x : Tape) (j p : Nat) (c : Code) : Nat → Tape
  | 0 => x
  | m+1 => replace (replace (write x j p c m) (loc j p m) (c m).left)
      (loc j p m+1) (c m).right

variable {j p k i m n : Nat} {s : Source}

theorem Op.effect (z : Op) (t : s.Trigger n j) (ge : s.edge n≤j) (u : Bool) :
    (((s.phase n j u).next z.left).next z.right)=s.phase n (j+2) (z.doIt u) ∧
    ((s.phase n j u).next z.left).bit=(!z.left) := by
  rw [phase_step (s:=s) (i:=j+1) (by omega),phase_step ge,t.one,t.zero]
  rcases z with ⟨x,y⟩
  cases x <;> cases y <;> cases u <;> simp [t.base,t.other,Op.doIt] <;> decide

theorem stable (x : Tape) (j p : Nat) (c : Code) (m : Nat)
    (h : ∀ k<m,i≠loc j p k ∧ i≠loc j p k+1) : write x j p c m i=x i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [write,replace,if_neg (h m (by omega)).2,replace,if_neg (h m (by omega)).1,
      ih (fun k hk => h k (by omega))]

theorem encoded (x : Tape) (j : Nat) (hp : 0<p) (c : Code) (hk : k<m) :
    write x j p c m (loc j p k)=(c k).left ∧
    write x j p c m (loc j p k+1)=(c k).right := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases eq : k=m
    · subst m;simp [write,replace]
    have h := loc_le j p (show k+1≤m by omega)
    rw [loc_step] at h
    rw [write,replace,if_neg (by omega),replace,if_neg (by omega),replace,if_neg (by omega),
      replace,if_neg (by omega)]
    exact ih (by omega)

theorem switches (d : s.Doubles n) (t : s.Trigger n j) (ge : s.edge (n+1)+2≤j)
    (c : Code) (m : Nat) (k : Nat) (lt : k<m) :
    let a := loc j (s.size n) k
    let y := write (s.tape n) j (s.size n) c m
    y a=(c k).left ∧ y (a+1)=(c k).right ∧
    scan y a=(!(c k).left) ∧ scan y (a+1)=fold c (k+1) := by
  let y := write (s.tape n) j (s.size n) c m
  let f := loc j (s.size n)
  have p := (ring s n).least.1
  have r := far (s:=s) n
  have e (k : Nat) : s.edge n≤f k := by unfold f loc;omega
  have w (k : Nat) (lt : k<m) : y (f k)=(c k).left ∧ y (f k+1)=(c k).right :=
    encoded _ _ p _ lt
  have step (k : Nat) (lt : k<m) (h : state y (f k)=s.phase n (f k) (fold c k)) :
      state y (f k+2)=s.phase n (f k+2) (fold c (k+1)) := by
    change state y (f k+1+1)=_
    rw [state,state,h,(w _ lt).1,(w _ lt).2]
    exact ((c k).effect (triggers d t ge k) (e k) _).1
  have key (k : Nat) (le : k≤m) :
      state y (f k)=s.phase n (f k) (fold c k) := by
    induction k with
    | zero =>
      change state y j=state (s.tape n) j
      apply before
      intro r hr
      exact stable _ j _ _ _ (fun k _ => by unfold loc;omega)
    | succ k ih =>
      have a : f (k+1)=f k+2*s.size n := loc_step _ _ _
      apply cross (i:=f k+2) (by have := e k;omega) (by omega)
        _ (step k (by omega) (ih (by omega)))
      intro i lo hi
      apply stable
      intro h _
      by_cases v : h≤k
      · have b : f h≤f k := loc_le _ _ v
        unfold f at *
        omega
      have b : f (k+1)≤f h := loc_le _ _ (by omega)
      unfold f at *
      omega
  have a := key k (by omega)
  have b := triggers d t ge k
  refine ⟨(w k lt).1,(w k lt).2,?_,?_⟩
  · change (state y (f k+1)).bit=_
    rw [state,a,(w k lt).1]
    exact ((c k).effect b (e k) _).2
  change (state y (f k+2)).bit=_
  rw [step k lt a]
  exact (b.output (e k) (fold c (k+1)) false).2

end Rule30.RingScan
