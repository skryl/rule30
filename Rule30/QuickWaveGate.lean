import Rule30.QuickWaveBit
import Rule30.QuickWaveLimit

/-!
Two raw cells can select the arrival time of an unbounded transmission.
One layout encodes all four messages in the first hit at one fixed
two-cell detector. With an optional left patch, three layouts give
exact tests for AND, XNOR, implication, XOR and NAND.
-/
namespace Rule30.Quick.Seven.Channel

abbrev Op := Fin 3
abbrev pair : Op := 0
abbrev parity : Op := 1
abbrev inverse : Op := 2

def space (g : Op) := if g=pair then 14 else if g=parity then 21 else 13
def seed (g : Op) := if g=pair then 0xfbd37 else if g=parity then 0xdf779 else 0xefe03
def slot (g : Op) := if g=pair then 2 else 15
def other (g : Op) := if g=pair then 3 else if g=parity then 16 else 20

def mask (g : Op) (a b : Bool) :=
  seed g ^^^ (a.toNat <<< slot g) ^^^ (b.toNat <<< other g)

def tx (g : Op) (n : Nat) (a b : Bool) := launch (offset (space g) n) (mask g a b)

def cert (g : Op) (a b : Bool) : Nat × Nat × Nat :=
  if g=pair then
    if b then (if a then (105,11,16) else (182,12,16))
    else (if a then (203,10,7) else (182,10,7))
  else if g=parity then
    if b then (if a then (308,17,3) else (196,17,3))
    else (if a then (126,18,3) else (175,18,12))
  else
    if b then (if a then (182,10,36) else (175,9,26))
    else (if a then (175,9,36) else (175,9,7))

def stop (g : Op) (a b : Bool) :=
  let z := cert g a b
  z.1 + (20+70*(z.2.1+2))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
private theorem checked : ∀ g : Op, ∀ a b : Bool,
    let z := cert g a b
    Launch (space g) (mask g a b) z.1 z.2.1 z.2.2 := by decide +kernel

abbrev Source (x : Row) (g : Op) (n : Nat) (a b : Bool) :=
  Loaded x (space g) n (mask g a b)

variable {x : Row} {g : Op} {n : Nat} {a b : Bool}

theorem receives (h : Source x g n a b) : First x (stop g a b + 70*n) := by
  have eq := h.first (checked g a b)
  rw [show stop g a b + 70*n=(cert g a b).1+(20+70*(n+(cert g a b).2.1+2)) by
    dsimp only [stop];omega]
  exact eq

theorem arrival (g : Op) (n : Nat) (a b : Bool) :
    First (tx g n a b) (stop g a b+70*n) := receives (fun _ _ => rfl)

private theorem places : ∀ g : Op, ∀ a b : Bool,
    (base 0 (slot g) ^^ (mask g a b).testBit (slot g))=a ∧
    (base 0 (other g) ^^ (mask g a b).testBit (other g))=b := by decide +kernel

private theorem bit (k j : Nat) (v : Bool) :
    (v.toNat <<< k).testBit j=(decide (j=k) && v) := by
  cases v
  · simp
  rw [Bool.toNat_true,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
  simp [eq_comm]

def first (g : Op) (n : Nat) := offset (space g) n+slot g
def last (g : Op) (n : Nat) := offset (space g) n+other g

private theorem query (g : Op) (n : Nat) (a b : Bool) (i : Nat) :
    tx g n a b (↑(offset (space g) n+i:Nat))= (base 0 i ^^ (mask g a b).testBit i) := by
  rw [tx,launch,signal,Int.natCast_add,if_neg (by omega),shift _ _ _ (by unfold offset;omega),
    show (↑(offset (space g) n)+↑i-(↑(offset (space g) n):Int)).toNat=i by omega]

theorem raw (g : Op) (n : Nat) (a b : Bool) (i : Int) :
    tx g n a b i=
      if i=↑(first g n) then a else if i=↑(last g n) then b else tx g n false false i := by
  split
  · next e => rw [e,first,query];exact (places g a b).1
  split
  · next e => rw [e,last,query];exact (places g a b).2
  rename_i e f
  rw [tx,tx,launch,launch,signal,signal]
  split
  · rfl
  have u : (i-↑(offset (space g) n)).toNat ≠ slot g := by unfold first at e;omega
  have v : (i-↑(offset (space g) n)).toNat ≠ other g := by unfold last at f;omega
  simp only [mask,Nat.testBit_xor,bit,decide_eq_false u,decide_eq_false v,Bool.false_and,Bool.xor_false]

theorem separate (g : Op) (n : Nat) : 0<first g n ∧ first g n<last g n := by
  have e : slot g<other g := (show ∀ h : Op, slot h<other h by decide) g
  unfold first last offset
  omega

theorem recover {c d : Bool} (h : Source x pair n a b)
    (u : First x (stop pair c d + 70*n)) : a=c ∧ b=d := by
  have e := receives h
  have eq : stop pair a b=stop pair c d := by
    by_cases l : stop pair a b<stop pair c d
    · exact (u.2 _ (by omega) e.1).elim
    by_cases r : stop pair c d<stop pair a b
    · exact (e.2 _ (by omega) u.1).elim
    omega
  exact (show ∀ i j k m : Bool, stop pair i j=stop pair k m → i=k ∧ j=m by
    decide +kernel) a b c d eq

theorem clock (h : Source x g n a b) : Left x (base 0) := by
  intro i hi
  rw [h i (by unfold reach;omega),launch,signal,if_pos (by unfold offset;omega),Bool.xor_false]

theorem threshold (h : Source x g n a b) (k : Nat) :
    Watched.alarm.eventually (accept (k+70*n) x) ↔ stop g a b≤k := by
  rw [(receives h).byLimit (clock h)]
  omega

theorem tests (n : Nat) (a b : Bool) :
    (Watched.alarm.eventually (accept (1035+70*n) (tx pair n a b)) ↔ (a&&b)=true) ∧
    (Watched.alarm.eventually (accept (1042+70*n) (tx pair n a b)) ↔ (a==b)=true) ∧
    (Watched.alarm.eventually (accept (1063+70*n) (tx pair n a b)) ↔ (!b||a)=true) ∧
    (Watched.alarm.eventually (accept (1546+70*n) (tx parity n a b)) ↔ (a^^b)=true) ∧
    (Watched.alarm.eventually (accept (965+70*n) (tx inverse n a b)) ↔ (a&&b)=false) := by
  have source (g : Op) : Source (tx g n a b) g n a b := fun _ _ =>rfl
  rw [threshold (source pair),threshold (source pair),threshold (source pair),
    threshold (source parity),threshold (source inverse)]
  cases a <;> cases b <;> decide +kernel

theorem accepted (g : Op) (limit n : Nat) (a b : Bool) (i : Int) :
    accept limit (tx g n a b) i =
      if i=↑(first g n) then a else if i=↑(last g n) then b else
        accept limit (tx g n false false) i := by
  have p := separate g n
  rw [accept,accept]
  by_cases h : i≤0
  · rw [if_pos h,if_neg (show i≠↑(first g n) by omega),if_neg (show i≠↑(last g n) by omega),if_pos h]
  rw [if_neg h,if_neg h,raw]

theorem clear (g : Op) (n : Nat) (a b : Bool) (i : Int) (hi : ↑(offset (space g) n)+21≤i) :
    tx g n a b i=base 0 i := by
  have p := (show ∀ g : Op, ∀ a b : Bool, mask g a b < 2^21 by decide +kernel) g a b
  have q : (mask g a b).testBit (i-↑(offset (space g) n)).toNat=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le p (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [tx,launch,signal,if_neg (by omega),q,Bool.xor_false]

end Rule30.Quick.Seven.Channel
