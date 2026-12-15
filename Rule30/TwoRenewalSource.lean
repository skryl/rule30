import Rule30.TwoRenewalClock

/-!
A finite control table for any two reload constants. Its size is
a+b+4. A lone zero enters the INC chain for that register. A joint
zero enters HALT. Neither chain contains a product or a phase pair.
-/
namespace Rule30.Two.Renewal.Source

inductive PC (a b : Nat)
  | first
  | positive
  | zero
  | halt
  | addX (i : Fin a)
  | addY (i : Fin b)
  deriving DecidableEq, Repr

abbrev State (a b : Nat) := Config (PC a b)

variable {a b : Nat}

def fillX : Nat → PC a b
  | 0 => .first
  | k+1 => if h : k<a then .addX ⟨k,h⟩ else .first

def fillY : Nat → PC a b
  | 0 => .first
  | k+1 => if h : k<b then .addY ⟨k,h⟩ else .first

def table : PC a b → Instr (PC a b)
  | .first => .decX .positive .zero
  | .positive => .decY .first (fillY b)
  | .zero => .decY (fillX a) .halt
  | .halt => .halt
  | .addX i => .incX (fillX i.val)
  | .addY i => .incY (fillY i.val)

def start (a b x y : Nat) : State a b := ⟨.first,x,y⟩
def follow (s : State a b) := iterateSource (step table) s

theorem add (s : State a b) (i j : Nat) : follow s (i+j)=follow (follow s i) j := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih =>
    rw [Nat.succ_add]
    exact ih (step table s)

theorem loadedX (a b x y k : Nat) (h : k≤a) :
    follow ⟨fillX k,x,y⟩ k=start a b (x+k) y := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [fillX,dif_pos (by omega)]
    change follow ⟨fillX k,x+1,y⟩ k=_
    rw [ih _ (by omega),show x+1+k=x+(k+1) by omega]

theorem loadedY (a b x y k : Nat) (h : k≤b) :
    follow ⟨fillY k,x,y⟩ k=start a b x (y+k) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [fillY,dif_pos (by omega)]
    change follow ⟨fillY k,x,y+1⟩ k=_
    rw [ih _ (by omega),show y+1+k=y+(k+1) by omega]

def cost (a b x y : Nat) := 2+(if x=0 then a else 0)+(if y=0 then b else 0)

theorem advance (a b x y : Nat) (h : ¬(x=0 ∧ y=0)) :
    follow (start a b x y) (cost a b x y)=start a b (debit a x) (debit b y) := by
  cases x with
  | zero =>
    cases y with
    | zero => exact False.elim (h ⟨rfl,rfl⟩)
    | succ y =>
      rw [show cost a b 0 (y+1)=2+a by rfl,add]
      exact (loadedX a b 0 y a (Nat.le_refl _)).trans (by rw [Nat.zero_add];rfl)
  | succ x =>
    cases y with
    | zero =>
      rw [show cost a b (x+1) 0=2+b by rfl,add]
      exact (loadedY a b x 0 b (Nat.le_refl _)).trans (by rw [Nat.zero_add];rfl)
    | succ y => rfl

def elapsed (a b x y : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => elapsed a b x y n+cost a b (amount a x n) (amount b y n)

theorem lower (a b x y n : Nat) : 2*n≤elapsed a b x y n := by
  induction n with
  | zero => rw [elapsed];omega
  | succ n ih => rw [elapsed,cost];omega

theorem amount_step (a x n : Nat) : amount a x (n+1)=debit a (amount a x n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (debit a x)

theorem active (a b x y n : Nat) (h : ∀ i, i<n → ¬Joint (due a x) (due b y) i) :
    follow (start a b x y) (elapsed a b x y n)=start a b (amount a x n) (amount b y n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have r := h n (by omega)
    simp only [Joint,due,decide_eq_true_eq] at r
    rw [elapsed,add,ih (fun i hi => h i (by omega)),advance _ _ _ _ r,amount_step,amount_step]

theorem forever (s : State a b) {i j : Nat} (h : stopped table (follow s i)) (l : i≤j) :
    stopped table (follow s j) := by
  rw [←Nat.add_sub_of_le l,add]
  unfold follow at h ⊢
  rw [fixed h]
  exact h

theorem first_stop (a b x y n : Nat) (e : First (due a x) (due b y) n) (t : Nat) :
    stopped table (follow (start a b x y) t) ↔ elapsed a b x y n+2≤t := by
  have u := active _ _ _ _ _ e.2
  obtain ⟨c,d⟩ := e.1
  simp only [due,decide_eq_true_eq] at c d
  rw [c,d] at u
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro l
    have z := forever _ h (show t≤elapsed a b x y n+1 by omega)
    rw [add,u] at z
    contradiction
  intro l
  apply forever _ _ l
  rw [add,u]
  rfl

theorem halts (a b x y : Nat) :
    Halts (step table) (stopped table) (start a b x y) ↔
    ∃ n, First (due a x) (due b y) n := by
  constructor
  · rintro ⟨t,h⟩
    apply Classical.byContradiction
    intro g
    have no (i : Nat) : ¬Joint (due a x) (due b y) i := by
      intro u
      obtain ⟨k,_,w⟩ := earliest u
      exact g ⟨k,w⟩
    have v := forever (start a b x y) (i:=t) h (show t≤elapsed a b x y t by
      have := lower a b x y t;omega)
    rw [active _ _ _ _ _ (fun i _ => no i)] at v
    contradiction
  rintro ⟨n,h⟩
  exact ⟨_,(first_stop _ _ _ _ _ h _).mpr (Nat.le_refl _)⟩

end Rule30.Two.Renewal.Source
