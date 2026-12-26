import Rule30.SuccinctWord
import Rule30.Plan.Packed

/-! A binary wire format for compact words. Counts and lengths use a
unary digit count, a zero, then that many binary digits low bit first.
The length bounds count actual bits including all headers. -/
namespace Rule30.Succinct
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 1700000

def digits (n : Nat) := List.ofFn (fun i : Fin (n.log2+1) => n.testBit i.val)
def number (n : Nat) := List.replicate (n.log2+1) true ++ false :: digits n

def unary : List Bool → Nat × List Bool
  | [] => (0,[])
  | false::xs => (0,xs)
  | true::xs => let (k,r) := unary xs; (k+1,r)

def readNumber (s : List Bool) : Nat × List Bool :=
  let (k,r) := unary s
  (pack (fun j => r[j]?.getD false) k,r.drop k)

theorem unary_ok (n : Nat) (xs : List Bool) :
    unary (List.replicate n true ++ false :: xs)=(n,xs) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.cons_append,unary,ih]

theorem number_ok (n : Nat) (xs : List Bool) :
    readNumber (number n ++ xs)=(n,xs) := by
  rw [readNumber,number,List.append_assoc,List.cons_append,unary_ok]
  simp only [List.drop_left' (show (digits n).length=n.log2+1 from List.length_ofFn),
    Prod.mk.injEq,and_true]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pack_bit]
  by_cases h : i<n.log2+1
  · rw [List.getElem?_append_left (by simpa [digits]),digits,List.getElem?_ofFn,dif_pos h]
    simp [h]
  have a := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt h)
  have b : n<2^i := Nat.lt_of_lt_of_le Nat.lt_log2_self a
  simp [h,Nat.testBit_lt_two_pow b]

theorem number_length (n : Nat) : (number n).length=2*n.log2+3 := by
  simp [number,digits]
  omega

namespace Word

def code : Word → List Bool
  | lit u => false :: false :: (number u.length ++ u)
  | join u v => false :: true :: (code u ++ code v)
  | copies n w => true :: false :: (number n ++ code w)

def parse : Nat → List Bool → Option (Word × List Bool)
  | 0,_ => none
  | _+1,false::false::s =>
    let (n,r) := readNumber s
    some (lit (r.take n),r.drop n)
  | k+1,false::true::s => do
    let (u,r) ← parse k s
    let (v,q) ← parse k r
    return (join u v,q)
  | k+1,true::false::s => do
    let (n,r) := readNumber s
    let (w,q) ← parse k r
    return (copies n w,q)
  | _+1,_ => none

theorem parse_ok (w : Word) (xs : List Bool) (fuel : Nat) (h : w.code.length≤fuel) :
    parse fuel (w.code ++ xs)=some (w,xs) := by
  induction w generalizing xs fuel with
  | lit u =>
    cases fuel with
    | zero => simp [code] at h
    | succ k =>
      simp only [code,List.cons_append,List.append_assoc,parse,number_ok,
        List.take_left,List.drop_left]
  | join u v a b =>
    simp only [code,List.length_cons,List.length_append] at h
    cases fuel with
    | zero => omega
    | succ k =>
      simp only [code,List.cons_append,List.append_assoc,parse,a _ k (by omega)]
      simp [b xs k (by omega)]
  | copies n w ih =>
    simp only [code,List.length_cons,List.length_append] at h
    cases fuel with
    | zero => omega
    | succ k =>
      simp only [code,List.cons_append,List.append_assoc,parse,number_ok]
      simp [ih xs k (by omega)]

/-- Reject malformed, truncated or noncanonical encodings by checking
the exact spelling. This step never expands a repeated block. -/
def decode (xs : List Bool) : Option Word := do
  let (w,_) ← parse xs.length xs
  if w.code=xs then some w else none

theorem roundtrip (w : Word) : decode w.code=some w := by
  have e := parse_ok w [] w.code.length (Nat.le_refl _)
  rw [List.append_nil] at e
  simp [decode,e]

theorem canonical {xs : List Bool} {w : Word} (h : decode xs=some w) : w.code=xs := by
  unfold decode at h
  cases a : parse xs.length xs with
  | none => simp [a] at h
  | some p =>
    rcases p with ⟨y,r⟩
    by_cases b : y.code=xs
    · have e : y=w := by simpa [a,b] using h
      exact e ▸ b
    simp [a,b] at h

theorem exponent (w : Word) (n : Nat) :
    (copies (2^n) w).width=2^n*w.width ∧
    (copies (2^n) w).code.length=w.code.length+2*n+5 := by
  refine ⟨rfl,?_⟩
  rw [code,List.length_cons,List.length_cons,List.length_append,number_length,Nat.log2_two_pow]
  omega

end Word
end Rule30.Succinct
