import Rule30.FixedProgram
import Rule30.RightMemory

/-!
A left half-line can deliver a finite command trace with prescribed
right responses at the low ticks. The ending half-line is free. The
same construction can move the interface left or right between commands.
-/
namespace Rule30.Motion
open Center Center.Cycle Center.Masks Center.Reverse

abbrev Tape := Nat → Bool
abbrev Script := List (Bool×Bool)

def words (n c r : Nat) : Script :=
  List.ofFn fun i : Fin n => (c.testBit i.val,r.testBit i.val)

def code (y : Tape) : Script → Tape
  | [], n => y n
  | q::qs, n => (Latched.pairs (code y qs) q n).1

def scan (n target : Nat) : Script → Nat
  | [] => target
  | q::qs => mask n q.1 q.2 &&& pre n q.1 (scan n target qs)

def Left (x : Row) (j : Int) (y : Tape) := ∀ n : Nat, x (j-n)=y n

def Tailed (y : Tape) (a : Nat) := ∀ j : Nat, y (a+j)=Latched.col (296+j) 0

variable {x : Row} {j : Int} {y : Tape} {n a w u : Nat} {q : Bool×Bool} {qs : Script}

theorem Tailed.code_of (h : Tailed y a) (s : Script) :
    Tailed (code y s) (a+144*s.length) := by
  induction s with
  | nil => exact h
  | cons q s ih =>
    intro i
    rw [List.length_cons,show a+144*(s.length+1)=a+144*s.length+144 by omega,
      code,Latched.track _ _ _ ih]

theorem Left.head (h : Left x j y) : x j=y 0 := by simpa using h 0

theorem Left.next (h : Left x j (code y (q::qs)))
    (r : x j=false → x (j+1)=q.2) : Left (step x) j (code y qs) := by
  intro i
  rw [step,show j-↑i-1=j-↑(i+1:Nat) by omega,h,h,code,code,Latched.pairs]
  have e : ((Latched.pairs (code y qs) q i).1 || x (j-i+1)) =
      ((Latched.pairs (code y qs) q i).1 || (Latched.pairs (code y qs) q i).2) := by
    cases i
    · rw [Int.natCast_zero,Int.sub_zero,Latched.pairs]
      by_cases c : q.1=false
      · rw [r (h.head.trans c)]
      simp [show q.1=true by cases k : q.1 <;> simp_all]
    · rename_i i
      rw [show j-↑(i+1:Nat)+1=j-i by omega,h]
      rfl
  change localRule (localRule _ _ _) _ _ = _
  rw [localRule,e,localRule]
  simp [Bool.xor_assoc]

theorem Left.execute (h : Left x j (code y qs)) (pos : 0<n)
    (m : Member x j n (scan n w qs)) :
    Left (run x qs.length) j y ∧ Member (run x qs.length) j n w := by
  induction qs generalizing x with
  | nil => exact ⟨h,m⟩
  | cons q qs ih =>
    rw [scan,Member,Nat.testBit_and,Bool.and_eq_true] at m
    have e : x j=q.1 := h.head
    rw [←e] at m
    have p := h.next (fun lo => mask_ok pos lo m.1)
    rw [List.length_cons,Nat.add_comm,run_add]
    exact ih p (pre_step _ _ _ _ m.2)

theorem restrict (h : Member x j n w) (e : w &&& u=w) : Member x j n u := by
  have k : Member x j n (w &&& u) := by rw [e];exact h
  rw [Member,Nat.testBit_and,Bool.and_eq_true] at k
  exact k.2

def push (v : Bool) (y : Tape) : Tape
  | 0 => v
  | n+1 => y n

def place (y : Tape) : List Bool → Tape
  | [] => y
  | b::bs => push b (place y bs)

def pin (v : Bool) (u : Nat) :=
  repeatBlock 4096 (compact 12 (u >>> v.toNat) 12) 1

def pins (u : Nat) : List Bool → Nat
  | [] => u
  | v::vs => pin v (pins u vs)

variable {v : Bool} {vs : List Bool}

theorem Left.drop (h : Left x j (push v y)) : Left x (j-1) y := by
  intro i
  rw [show j-1-↑i=j-↑(i+1:Nat) by omega,h,push]

theorem Left.unshift (h : Left x j (push v y)) (m : Member x j 13 (pin v u)) :
    Member x (j-1) 13 u := by
  rw [Member,pin,repeat_bit,decide_eq_true (show word x (j+1) 13<4096*2^1 from short _ _ 13),
    Bool.true_and,show 4096=2^12 by decide,crop,compact_even _ (short _ _ _),
    Nat.testBit_shiftRight] at m
  have e : x j=v := h.head
  rw [Member,Int.sub_add_cancel,word,e]
  exact m

theorem Left.attach (h : Left x j (place y vs)) (m : Member x j 13 (pins u vs)) :
    Left x (j-vs.length) y ∧ Member x (j-vs.length) 13 u := by
  induction vs generalizing j with
  | nil => simpa using And.intro h m
  | cons v vs ih =>
    rw [List.length_cons,show j-↑(vs.length+1:Nat)=j-1-vs.length by omega]
    rw [place] at h
    exact ih h.drop (h.unshift m)

theorem Tailed.place_of (h : Tailed y a) (vs : List Bool) :
    Tailed (place y vs) (a+vs.length) := by
  induction vs with
  | nil => exact h
  | cons v vs ih =>
    intro i
    rw [List.length_cons,show a+(vs.length+1)+i=a+vs.length+i+1 by omega,place,push]
    exact ih i

def skip (y : Tape) : Tape := fun n => y (n+1)

theorem Left.shift (h : Left x j (skip y)) (e : x (j+1)=y 0) :
    Left x (j+1) y := by
  rintro (_|n)
  · simpa using e
  rw [show j+1-↑(n+1:Nat)=j-↑n by omega,h]
  rfl

theorem Tailed.omit_of (h : Tailed y (a+1)) : Tailed (skip y) a := by
  intro i
  rw [skip,show a+i+1=a+1+i by omega]
  exact h _

end Rule30.Motion
