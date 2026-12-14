import Rule30.ForwardProgram

/-!
On every archived register the high ray alternates between b and
a XOR b. The controller bit a is recovered at each new visit. A separate
diagnostic replaces any set of high rays after the XOR, once. The new
high bits control a physical gate in the next ordinary tick and the
conditional writes continue at all later visits.
-/
namespace Rule30.Twin.Dual.Bank
open RingScan

variable (D : Nat)
variable {x y : Tape} {i n m : Nat} {s : Pair} {f : Update}

theorem before_zero (a : n<m) : stamp D n 2<stamp D m 0 := by
  have b := gap D n
  have c := ordered D (show n+1≤m by omega)
  exact Nat.lt_of_lt_of_le (local_order D n 2)
    (chronology D (by omega) (by unfold count;omega))

/-- The primary sample of any future visit acts like two ordinary
steps from the secondary sample of this visit, on the old window. -/
theorem to_start (y : Tape) (a : n<m) (j : Nat) (h : j<span D n) :
    atTime y (stamp D m 0-stamp D n 2) j=steps y 2 j := by
  have b := gap D n
  have c := ordered D (show n+1≤m by omega)
  have w : count D n 2≤count D m 0 := by unfold count;omega
  obtain ⟨l,e⟩ := Nat.exists_eq_add_of_le w
  rw [elapsed D y (Nat.le_of_lt a) e (Nat.lt_of_lt_of_le h (wider D (by omega)))]
  have t := aligned D (steps y (count D n 2)) (Nat.le_of_lt a) 0 j h
  rw [e,passes_add,reverse_cancel] at t
  have q : steps y (count D n 2)=steps (steps y 2) (count D n 0) := by
    rw [← steps_add,show count D n 2=2+count D n 0 by unfold count;omega]
  rw [q,reverse_cancel] at t
  exact t

theorem local_mix (x : Tape) (i : Nat) : steps x 2 (i+32)=
    ((x (i+32) ^^ (x (i+31) || x (i+30))) ^^
     ((x (i+31) ^^ (x (i+30) || x (i+29))) ||
      (x (i+30) ^^ (x (i+29) || x (i+28))))) := by
  rfl

theorem Window.readback (w : Window x i s f)
    (a : ∀ j<i+32,i+28≤j → y j=passes x 2 j) :
    steps y 1 (i+32)=(y (i+32) ^^ (!s.a)) ∧
    steps y 2 (i+32)=(y (i+32) ^^ s.a) := by
  have h := w.mixed
  dsimp only at h
  obtain ⟨u,v,g,_⟩ := h
  constructor
  · change (y (i+32) ^^ (y (i+31) || y (i+30)))=_
    rw [a (i+31) (by omega) (by omega),a (i+30) (by omega) (by omega),u,v]
    simp
  have t : steps (passes x 2) 2 (i+32)=s.b :=
    (congrFun (cancel x 2) (i+32)).trans (congrArg Pair.b w.read)
  rw [local_mix,g] at t
  rw [local_mix,a (i+31) (by omega) (by omega),a (i+30) (by omega) (by omega),
      a (i+29) (by omega) (by omega),a (i+28) (by omega) (by omega)]
  simp only [Bool.xor_assoc] at t ⊢
  have aux (l r k : Bool) : (l ^^ (r ^^ k))=r → k=l := by
    cases l <;> cases r <;> cases k <;> decide
  exact congrArg (fun z => y (i+32) ^^ z) (aux _ _ _ t)

/-- Replace just the high cell of each indicated record. -/
def assign (D : Nat) (x : Tape) (v : Nat → Bool) : Nat → Tape
  | 0 => x
  | n+1 => replace (assign D x v n) (start D n+32) (v n)

variable (v : Nat → Bool)

theorem modified (x : Tape) (h : i<n) : assign D x v n (start D i+32)=v i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases b : i=n
    · subst i;rw [assign,replace,if_pos rfl]
    have a := separate D (show i<n by omega)
    rw [assign,replace,if_neg (by omega),ih (by omega)]

theorem outside (x : Tape) (n j : Nat) (a : ∀ i<n,j≠start D i+32) :
    assign D x v n j=x j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [assign,replace,if_neg (a n (by omega)),ih (fun k h => a k (by omega))]

theorem preserved (x : Tape) (n i j : Nat) (u : j<start D i+32) (l : start D i≤j) :
    assign D x v n j=x j := by
  apply outside
  intro r _
  by_cases b : r<i
  · have := separate D b;omega
  by_cases c : i<r
  · have := separate D c;omega
  rw [show r=i by omega]
  omega

theorem second (x : Tape) (n j : Nat) (u : j<span D n) :
    frame D x n 2 j=passes (frame D x n 0) 2 j := by
  rw [frame,frame]
  have a : stamp D n 0≤stamp D n 2 := chronology D (Nat.le_refl _) (by unfold count;omega)
  have e := elapsed D (atTime x (stamp D n 0)) (n:=n) (m:=n) (r:=0) (s:=2) (l:=2)
    (Nat.le_refl _) (by unfold count;omega)
    (Nat.lt_of_lt_of_le u (wider D (by omega)))
  rw [following,Nat.add_sub_of_le a] at e
  exact e

theorem targets (v₀ : Nat → Pair) (ops : Nat → Update) (a : i≤D+n) (b : n<m) :
    let x := seed D v₀ ops
    let s := valueAt D v₀ ops i
    let j := start D i+32
    let y := assign D (frame D x n 2) v (D+n+1)
    let z := atTime y (stamp D m 0-stamp D n 2)
    frame D x n 0 j=s.b ∧ frame D x n 2 j=(s.a ^^ s.b) ∧
    y j=v i ∧ atTime y 1 j=(v i ^^ (!s.a)) ∧
    ports z (start D i)=⟨s.a,v i ^^ s.a⟩ ∧
    atTime y (stamp D m 2-stamp D n 2) j=v i := by
  let x := seed D v₀ ops
  let s := valueAt D v₀ ops i
  let y := assign D (frame D x n 2) v (D+n+1)
  have h : start D i+110≤span D n := fits D a
  have w : Window (frame D x n 0) (start D i) s (opcode D ops i) := active D _ _ a
  have q (j : Nat) (l : start D i≤j) (u : j<start D i+32) :
      y j=passes (frame D x n 0) 2 j := by
    rw [show y j=frame D x n 2 j from preserved D v _ _ i j u l,second D _ _ _ (by omega)]
  have lo : steps y 2 (start D i+12)=s.a := by
    have e : steps y 2 (start D i+12)=steps (passes (frame D x n 0) 2) 2 (start D i+12) :=
      local_steps _ _ (fun j _ _ => q j (by omega) (by omega))
    rw [e,cancel]
    exact congrArg Pair.a w.read
  have high : y (start D i+32)=v i := modified D v _ (by omega)
  have pair := w.readback (y:=y) (fun j u l => q j (by omega) u)
  rw [high] at pair
  dsimp only
  refine ⟨congrArg Pair.b w.read,?_,high,?_,?_,?_⟩
  · rw [second D x n _ (by omega)];exact w.mixed.2.2.1
  · rw [run_eq];exact pair.1
  · change ports (atTime y (stamp D m 0-stamp D n 2)) (start D i)=_
    rw [ports,to_start D _ b _ (by omega),to_start D _ b _ (by omega),lo,pair.2]
  rw [restored D _ (Nat.le_of_lt b) _ _ (by omega)]
  exact high

end Rule30.Twin.Dual.Bank
