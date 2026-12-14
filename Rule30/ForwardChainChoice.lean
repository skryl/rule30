import Rule30.ForwardChainRewrite
import Rule30.ForwardChainEncoding

/-!
Arbitrarily old operands. Two ordinary inputs may differ in just one
of the four raw cells at read time. With only inverters after that
record, its chosen output distinguishes every later write. An equal
chosen output gives equal later selectors and writes, regardless of
the unselected pair.
-/
namespace Rule30.Twin.Dual.Chain

variable (p : Program) (s : Bool) (i : Nat) (d e : Cell)

theorem earlier (k : Nat) (a : k≤i) : value (change p i d) s k=value p s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [value,value,ih (by omega),change,if_neg (by omega)]

theorem chosen : value (change p i d) s (i+1)=d.eval (value p s i) := by
  rw [value,earlier p s i d i (Nat.le_refl _),change,if_pos rfl]

theorem auto (a : shift p (i+1)=defaults) (k : Nat) (b : i+1≤k) :
    value (change p i d) s (k+1)=(!value (change p i d) s k) := by
  have h := congrFun a (k-(i+1))
  rw [shift,show i+1+(k-(i+1))=k by omega] at h
  rw [value,change,if_neg (by omega),h]
  exact invert_bit _

theorem preserved (a : shift p (i+1)=defaults) (k : Nat) (b : i+1≤k) :
    value (change p i d) s k=value (change p i e) s k ↔
      d.eval (value p s i)=e.eval (value p s i) := by
  induction b with
  | refl => rw [chosen,chosen]
  | @step k u ih => rw [auto _ _ _ _ a _ u,auto _ _ _ _ a _ u,← ih];simp

theorem subsequent (a : shift p (i+1)=defaults) {k n : Nat} (b : i≤k) (c : k≤n) :
    let answer (z : Cell) := frame (change p i z) s n (k+4) (flag p k)
    answer d=answer e ↔ d.eval (value p s i)=e.eval (value p s i) := by
  have h (z : Cell) :
      frame (change p i z) s n (k+4) (flag p k)=value (change p i z) s (k+1) := by
    rw [flag,← size_same p i z k]
    exact (swept _ _ (by omega : k≤n+1)).answer
  dsimp only
  rw [h d,h e,preserved _ _ _ _ _ a _ (by omega)]

def literal (q last v : Bool) : Cell :=
  if q then ⟨if last then ⟨true,!v⟩ else ⟨!v,true⟩,⟨false,false⟩⟩
  else ⟨⟨true,true⟩,if last then ⟨false,v⟩ else ⟨v,false⟩⟩

def offset (q last : Bool) :=
  if q then (if last then 6 else 0) else (if last then 33 else 30)

theorem literal_effect (q last v : Bool) : (literal q last v).eval s=(decide (s=q) && v) := by
  cases q <;> cases last <;> cases v <;> cases s <;> rfl

theorem one_bit (q last : Bool) (x : RingScan.Tape) (j : Nat) :
    load x i (literal q last true) j=
      (if j=i+offset q last then !(load x i (literal q last false) j)
      else load x i (literal q last false) j) := by
  by_cases h : j=i
  · subst j;cases q <;> cases last <;> simp [load,literal,offset]
  by_cases u : j=i+6
  · subst j;cases q <;> cases last <;> simp [load,literal,offset]
  by_cases b : j=i+30
  · subst j;cases q <;> cases last <;> simp [load,literal,offset]
  by_cases a : j=i+33
  · subst j;cases q <;> cases last <;> simp [load,literal,offset]
  cases q <;> cases last <;> simp [load,literal,offset,h,u,b,a]

theorem single_input (q last : Bool) {n j : Nat} (h : j<width p n i) :
    let sample (v : Bool) := frame (change p i (literal q last v)) s n i j
    sample true=(if j=base p i+offset q last then !(sample false) else sample false) := by
  dsimp only
  rw [← changed_frame _ _ _ _ _ h,← changed_frame _ _ _ _ _ h,rewriteAt,rewriteAt,one_bit]

theorem selected_only (a : shift p (i+1)=defaults) {k n : Nat} (b : i≤k) (c : k≤n)
    (q last : Bool) :
    let answer (v : Bool) := frame (change p i (literal q last v)) s n (k+4) (flag p k)
    answer true≠answer false ↔ value p s i=q := by
  dsimp only
  have h := subsequent p s i (literal q last true) (literal q last false) a b c
  dsimp only at h
  rw [Ne,h,literal_effect,literal_effect]
  simp

end Rule30.Twin.Dual.Chain
