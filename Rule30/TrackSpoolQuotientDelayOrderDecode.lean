import Rule30.TrackSpoolQuotientDelayOrder

/-!
There is no collision of ordered queues at the same phase and input
length. The inverse is a statement about the representation. It is not
a step of the Rule 30 machine.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Order

def bits : Nat → Nat → Word
  | 0,_ => []
  | n+1,k => decide (k%2=1)::bits n (k/2)

def decode (p : CTS.Program) (i : Fin p.size) : Nat → Nat → Word
  | 0,_ => []
  | n+1,k =>
    let a := p.rules i
    let r := radix a
    let u := if k%r=0 then [] else bits a.length (k%r)
    u++decode p (Tag.next (p:=p) i) n (k/r)

theorem low (w v : Word) : bits w.length (binary (w++v))=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,List.cons_append,binary,bits,
      show (b.toNat+2*binary (w++v))%2=b.toNat by cases b <;> simp <;> omega,
      show (b.toNat+2*binary (w++v))/2=binary (w++v) by cases b <;> simp <;> omega,
      ih,show decide (b.toNat=1)=b by cases b <;> decide]

theorem unit (w : Word) (b : Bool) (v : Word) :
    let a := binary (reserve w b++v)
    let r := radix w
    (if a%r=0 then [] else bits w.length (a%r))=(if b then w else []) ∧
      a/r=binary v := by
  have l : binary (reserve w b)<radix w := by
    have f := fits (reserve w b)
    rwa [(reserved w b).2] at f
  have r : 0<radix w := Nat.two_pow_pos _
  dsimp only
  rw [joined,(reserved w b).2,←show radix w=2^(packet w).length by rfl,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,Nat.add_mul_div_left _ _ r,
    Nat.div_eq_of_lt l,Nat.zero_add,(reserved w b).1]
  cases b with
  | false => exact ⟨rfl,rfl⟩
  | true =>
    rw [if_pos rfl,if_pos rfl]
    by_cases e : w=[]
    · subst w;exact ⟨rfl,rfl⟩
    rw [if_neg (show binary (packet w)≠0 by rw [Ne,nonempty];exact e)]
    refine ⟨?_,rfl⟩
    rw [packet]
    split
    · exact low w _
    simpa using low w []

variable {p : CTS.Program}

theorem read (i : Fin p.size) (w : Word) :
    decode p i w.length (pending p i w)=Tag.writes p i w := by
  rw [contents]
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    have e := unit (p.rules i) b (expanded p (Tag.next (p:=p) i) w)
    dsimp only at e
    rw [expanded,List.length_cons,decode,Tag.writes]
    rw [e.1,e.2,ih]

theorem correct (i : Fin p.size) (w : Word) :
    decode p i w.length (pending p i w)=(Tag.state p i w).tape := by
  have a := Tag.sweep (p:=p) i w []
  rw [List.append_nil,List.nil_append] at a
  rw [read,Tag.state,a]

theorem distinguish (i : Fin p.size) (v w : Word) (l : v.length=w.length)
    (h : (Tag.state p i v).tape≠(Tag.state p i w).tape) :
    pending p i v≠pending p i w := by
  intro e
  apply h
  rw [←correct,←correct,l,e]

theorem zero (i : Fin p.size) (w : Word) :
    pending p i w=0 ↔ CTS.halted (Tag.state p i w) := by
  have z : Tag.writes p i w=(Tag.state p i w).tape := (read i w).symm.trans (correct i w)
  rw [CTS.halted,←z,contents]
  clear z
  induction w generalizing i with
  | nil => exact iff_of_true rfl rfl
  | cons b w ih =>
    have k := ih (Tag.next (p:=p) i)
    rw [expanded,joined,(reserved _ _).1,Tag.writes]
    have l := Nat.two_pow_pos (reserve (p.rules i) b).length
    cases b <;> simp [nonempty,k,Nat.mul_eq_zero,Nat.ne_of_gt l]

end Rule30.TrackSpool.Quotient.Delay.Order
