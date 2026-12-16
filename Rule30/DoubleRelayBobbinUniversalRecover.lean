import Rule30.DoubleRelayBobbinUniversalDigits

/-! A decoder for the varying input number. The number of set bits
in the saved program is exactly three times the number of instructions.
Thus the decoder needs no externally supplied program length. -/
namespace Rule30.DoubleRelay.Bobbin.Universal
open Two
set_option Elab.async false

def ones (n : Nat) : Nat :=
  if h : 0<n then n%2 + ones (n/2) else 0
termination_by n
decreasing_by exact Nat.div_lt_self h (by decide)

theorem onesField (n t : Nat) : ones (field n t) = 1+ones t := by
  induction n with
  | zero =>
    rw [field,ones,dif_pos (by omega),show (2*t+1)%2=1 by omega,
      show (2*t+1)/2=t by omega]
  | succ n ih =>
    have h : 0<field n t := by rw [fieldPower];exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    rw [field,ones,dif_pos (by omega),Nat.mul_mod_right,Nat.zero_add,
      Nat.mul_div_cancel_left _ (by decide : 0<2),ih]

variable {m : Nat}

theorem onesEmit (a : Instr (Fin m)) (t : Nat) : ones (emit a t) = 3+ones t := by
  cases a <;> simp only [emit,line,onesField] <;> omega

theorem onesTable (w : List (Instr (Fin m))) :
    ones (w.foldr emit 0) = 3*w.length := by
  induction w with
  | nil => rw [List.foldr_nil,ones,dif_neg (by decide)];rfl
  | cons _ _ ih => rw [List.foldr_cons,onesEmit,ih,List.length_cons];omega

def arity (n : Nat) := ones (exponent 7 n)/3

theorem countLabels (p : Fin m → Instr (Fin m)) (s : Config (Fin m)) :
    arity (number p s) = m := by
  rw [arity,number,programDigit,data,onesTable,List.length_ofFn,
    Nat.mul_div_cancel_left _ (by decide : 0<3)]

def make (m op a b : Nat) : Instr (Fin m) :=
  match op with
  | 1 => if g : a<m then .incX ⟨a,g⟩ else .halt
  | 2 => if g : a<m then .incY ⟨a,g⟩ else .halt
  | 3 => if g : a<m ∧ b<m then .decX ⟨a,g.1⟩ ⟨b,g.2⟩ else .halt
  | 4 => if g : a<m ∧ b<m then .decY ⟨a,g.1⟩ ⟨b,g.2⟩ else .halt
  | _ => .halt

def parse (m n : Nat) : Instr (Fin m) × Nat :=
  let (op,r) := unfield n
  let (a,s) := unfield r
  let (b,t) := unfield s
  (make m op a b,t)

theorem parseEmit (a : Instr (Fin m)) (n : Nat) : parse m (emit a n)=(a,n) := by
  cases a <;> simp [parse,emit,line,recoverField,make]

def rows (m : Nat) : Nat → Nat → List (Instr (Fin m))
  | 0, _ => []
  | k+1, n =>
    let (a,r) := parse m n
    a :: rows m k r

theorem rowsTable (w : List (Instr (Fin m))) :
    rows m w.length (w.foldr emit 0)=w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.foldr_cons,List.length_cons,rows,parseEmit];simp only [ih]

def recoverProgram (m n : Nat) : Fin m → Instr (Fin m) := fun q =>
  ((rows m m (exponent 7 n))[q.val]?).getD .halt

def recoverState (m n : Nat) : Option (Config (Fin m)) :=
  let j := exponent 2 n / 3
  if h : j<m then some ⟨⟨j,h⟩,exponent 11 n,exponent 13 n⟩ else none

theorem readProgram (p : Fin m → Instr (Fin m)) (s : Config (Fin m)) :
    recoverProgram m (number p s)=p := by
  have r := rowsTable (List.ofFn p)
  rw [List.length_ofFn] at r
  funext q
  rw [recoverProgram,number,programDigit,data,r,
    List.getElem?_eq_getElem (by rw [List.length_ofFn];exact q.isLt),List.getElem_ofFn]
  rfl

theorem readState (p : Fin m → Instr (Fin m)) (s : Config (Fin m)) :
    recoverState m (number p s)=some s := by
  simp only [recoverState,number,indexDigit,Nat.mul_div_cancel_left _ (by decide : 0<3),
    xDigit,yDigit,dif_pos s.pc.isLt]

def recover (n : Nat) : Σ k, (Fin k → Instr (Fin k)) × Option (Config (Fin k)) :=
  ⟨arity n,recoverProgram (arity n) n,recoverState (arity n) n⟩

theorem roundTrip (p : Fin m → Instr (Fin m)) (s : Config (Fin m)) :
    recover (number p s)=⟨m,p,some s⟩ := by
  rw [recover,countLabels,readProgram,readState]

theorem nextInput (p : Fin m → Instr (Fin m)) (s : Config (Fin m))
    (h : ¬ stopped p s) :
    ∃ k, 0<k ∧ let r := iterateSource (Two.step program) (initial p s) k
               r.pc=entry ∧ r.y=0 ∧ recover r.x=⟨m,p,some (Two.step p s)⟩ := by
  obtain ⟨k,l,e⟩ := transition p s h
  exact ⟨k,l,by rw [e];exact ⟨rfl,rfl,roundTrip _ _⟩⟩

end Rule30.DoubleRelay.Bobbin.Universal
