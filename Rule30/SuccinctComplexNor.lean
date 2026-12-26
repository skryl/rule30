import Rule30.SuccinctCode

/-!
A circuit as a nesting of ordinary repetitions and zero padding.
A NOR instruction names two earlier wires, numbered from zero.
Missing and future wires read as false. Neither the repetition
counts nor the zero lengths require evaluation of any gate.
-/
namespace Rule30.Succinct.Complex.Nor
set_option maxHeartbeats 2000000
set_option Elab.async false

abbrev Gate := Nat × Nat
abbrev Program := List Gate

def read (h : List Bool) (i : Nat) := h[i]?.getD false
def fire (h : List Bool) (g : Gate) := !(read h g.1 || read h g.2)
def visit : Program → List Bool → List Bool
  | [], h => h
  | g::p, h => visit p (h ++ [fire h g])
def eval (p : Program) (o : Nat) (h : List Bool) := read (visit p h) o

def cap : Program → Nat
  | [] => 2
  | _::p => 16*cap p

theorem space (p : Program) : cap p=16^p.length*2 := by
  induction p with
  | nil => rfl
  | cons g p ih => rw [cap,ih,List.length_cons,Nat.pow_succ',Nat.mul_assoc]

theorem pos (p : Program) : 0<cap p := by
  rw [space]
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)

def digit (f : Nat → Nat) (g : Gate) := 2*(f g.1+f g.2)

def pack (f : Nat → Nat) (o : Nat) : Program → Nat
  | [] => f o
  | g::p => digit f g * cap p + pack f o p

def missing (h : List Bool) (i : Nat) := (!read h i).toNat
def unit (j i : Nat) := (decide (j=i)).toNat
def index (p : Program) (o : Nat) (h : List Bool) := pack (missing h) o p
def weight (p : Program) (o i : Nat) := pack (unit i) o p

theorem small (f : Nat → Nat) (l : ∀i,f i≤1) (o : Nat) (p : Program) :
    pack f o p<cap p := by
  induction p with
  | nil => exact Nat.lt_succ_of_le (l _)
  | cons g p ih =>
    have d : digit f g≤4 := by
      have a := l g.1
      have b := l g.2
      unfold digit
      omega
    have e := Nat.mul_le_mul_right (cap p) d
    rw [pack,cap]
    omega

theorem bound (p : Program) (o : Nat) (h : List Bool) : index p o h<cap p :=
  small _ (fun _ => Bool.toNat_le _) _ _

theorem light (p : Program) (o i : Nat) : weight p o i<cap p :=
  small _ (fun _ => Bool.toNat_le _) _ _

theorem assigned (h : List Bool) (b : Bool) (i : Nat) :
    missing h i=missing (h++[b]) i + (if b then unit h.length i else 0) := by
  unfold missing read unit
  by_cases a : i<h.length
  · rw [List.getElem?_append_left a,decide_eq_false (by omega : h.length≠i)]
    simp
  rw [List.getElem?_eq_none (by omega),List.getElem?_append_right (by omega)]
  by_cases e : h.length=i
  · subst i; cases b <;> simp
  rw [List.getElem?_eq_none (by simp;omega),decide_eq_false e]
  cases b <;> rfl

/-- One set wire reduces all future uses by a single fixed weight.
This includes both inputs of a gate when they name the same wire. -/
theorem subtract (p : Program) (o : Nat) (h : List Bool) (b : Bool) :
    index p o h=index p o (h++[b]) + (if b then weight p o h.length else 0) := by
  unfold index weight
  induction p with
  | nil => exact assigned _ _ _
  | cons g p ih =>
    simp only [pack,digit]
    rw [assigned h b g.1,assigned h b g.2,ih]
    cases b <;> simp only [if_true,if_false,Bool.false_eq_true,Nat.add_zero]
    rw [Nat.add_add_add_comm (missing (h++[true]) g.1),Nat.mul_add,Nat.add_mul]
    omega

def fill (n : Nat) (w : Word) := Word.join w (.zeros (n-w.width))

theorem fill_width {w : Word} {n : Nat} (h : w.width≤n) : (fill n w).width=n := by
  simp only [fill,Word.width,Word.zeros,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one]
  omega

theorem fill_bit {w : Word} {n i : Nat} (h : i<w.width) : (fill n w).bit i=w.bit i := by
  rw [fill,Word.bit,Word.lookup,if_pos h]
  rfl

/-- A gate takes a remainder with modulus 4C+W. Four copies
of the next word discard the residual high digit modulo C. -/
def stage (c w : Nat) (v : Word) :=
  fill (16*c) (.copies 2 (.join (.copies 4 v) (.zeros w)))

def logic (o : Nat) : Program → Nat → Word
  | [], _ => .lit [true,false]
  | _::p, i => stage (cap p) (weight p o i) (logic o p (i+1))

theorem width (o : Nat) (p : Program) (i : Nat) : (logic o p i).width=cap p := by
  induction p generalizing i with
  | nil => rfl
  | cons g p ih =>
    rw [logic,stage,cap]
    apply fill_width
    have e := light p o i
    simp only [Word.width,ih,Word.zeros,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one]
    omega

theorem atStage (v : Word) {c w x y : Nat} (e : v.width=c)
    (a : x<c) (b : y<c) (z : Bool) (u : x=y+(if z then w else 0))
    (d : Nat) (f : (z=true ∧ d=4) ∨ (z=false ∧ d≤2)) :
    (stage c w v).bit (d*c+x)=v.bit y := by
  let l := Word.join (.copies 4 v) (.zeros w)
  have s : l.width=4*c+w := by
    simp only [l,Word.width,e,Word.zeros,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one]
  have h : d*c+x<2*l.width := by
    rw [s]
    rcases f with f|f
    · rw [f.2];omega
    have := Nat.mul_le_mul_right c f.2
    omega
  have q : ∃k, k≤3 ∧ (d*c+x)%l.width=k*c+y := by
    rw [s]
    rcases f with ⟨rfl,rfl⟩|⟨rfl,j⟩
    · simp only [if_true] at u
      refine ⟨0,by decide,?_⟩
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    refine ⟨d,by omega,?_⟩
    simp only [Bool.false_eq_true,if_false,Nat.add_zero] at u
    have := Nat.mul_le_mul_right c j
    rw [Nat.mod_eq_of_lt (by omega),u]
  obtain ⟨k,r,g⟩ := q
  have m := Nat.mul_le_mul_right c r
  change (fill _ (.copies 2 l)).bit _=_
  rw [fill_bit (show d*c+x<(Word.copies 2 l).width from h),
    Word.copies_bit _ _ _ h,g]
  have j : k*c+y<(Word.copies 4 v).width := by rw [Word.width,e];omega
  rw [show l.bit (k*c+y)=(Word.copies 4 v).bit (k*c+y) by
    rw [Word.bit,show l=Word.join (.copies 4 v) (.zeros w) from rfl,Word.lookup,if_pos j]
    rfl,Word.copies_bit _ _ _ j,e,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt b]

theorem accessible (o : Nat) (p : Program) (h : List Bool) :
    (logic o p h.length).bit (index p o h)=eval p o h := by
  induction p generalizing h with
  | nil =>
    change (Word.lit [true,false]).bit (!read h o).toNat=read h o
    cases read h o <;> rfl
  | cons g p ih =>
    let z := fire h g
    have f : (z=true ∧ digit (missing h) g=4) ∨
        (z=false ∧ digit (missing h) g≤2) := by
      unfold z fire digit missing
      cases read h g.1 <;> cases read h g.2 <;> decide
    have a := atStage (logic o p (h.length+1)) (width _ _ _) (bound p o h)
      (bound p o (h++[z])) z (subtract p o h z) _ f
    have d := ih (h++[z])
    rw [List.length_append,List.length_singleton] at d
    rw [logic]
    exact a.trans d

end Rule30.Succinct.Complex.Nor
