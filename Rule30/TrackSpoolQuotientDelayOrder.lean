import Rule30.TrackSpoolQuotientDelayTag

/-!
A single generated delay carries ordered, variable-length appendant
contents. Every original position reserves the length of its appendant,
plus one presence bit only for a nonempty all-zero appendant. Empty
appendants need no space. An unselected appendant leaves a zero hole.
Each live data bit controls just one weight and is read exactly once.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Order
open HiddenFollow.Phase.Bridge (Arrival)

abbrev Word := List Bool

def binary : Word → Nat
  | [] => 0
  | b::v => b.toNat + 2*binary v

def packet (w : Word) := if w≠[] ∧ binary w=0 then w++[true] else w
def radix (w : Word) := 2^(packet w).length

theorem fits (w : Word) : binary w<2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [binary,List.length_cons,Nat.pow_succ]
    cases b <;> simp <;> omega

theorem joined (v w : Word) : binary (v++w)=binary v+2^v.length*binary w := by
  induction v with
  | nil => simp [binary]
  | cons b v ih =>
    rw [List.cons_append,binary,binary,ih,List.length_cons,Nat.pow_succ,Nat.mul_add,
      ←Nat.mul_assoc 2, Nat.mul_comm 2 (2^v.length)]
    omega

theorem nonempty (w : Word) : binary (packet w)=0 ↔ w=[] := by
  by_cases e : w=[]
  · subst w;decide
  refine iff_of_false ?_ e
  rw [packet]
  split
  · rw [joined,show binary [true]=1 by rfl,Nat.mul_one]
    have l : 0<2^w.length := Nat.two_pow_pos _
    omega
  rename_i g
  exact fun a => g ⟨e,a⟩

def plan (p : CTS.Program) (i : Fin p.size) (s : Nat) : Word → Code
  | [] => []
  | b::w =>
    let a := p.rules i
    (s*binary (packet a),!b)::plan p (Tag.next (p:=p) i) (s*radix a) w

def data (p : CTS.Program) (i : Fin p.size) (w : Word) := plan p i 1 w
def lane (p : CTS.Program) (i : Fin p.size) (w : Word) := invert (data p i w)
def pending (p : CTS.Program) (i : Fin p.size) (w : Word) := sum (lane p i w)

def reserve (w : Word) (b : Bool) :=
  if b then packet w else List.replicate (packet w).length false

def expanded (p : CTS.Program) (i : Fin p.size) : Word → Word
  | [] => []
  | b::v => reserve (p.rules i) b ++ expanded p (Tag.next (p:=p) i) v

def weights (p : CTS.Program) (i : Fin p.size) (s : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => (s*binary (packet (p.rules i))) ::
      weights p (Tag.next (p:=p) i) (s*radix (p.rules i)) n

theorem zeros (n : Nat) : binary (List.replicate n false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,binary,ih];rfl

theorem reserved (w : Word) (b : Bool) :
    binary (reserve w b)=(if b then binary (packet w) else 0) ∧
    (reserve w b).length=(packet w).length := by
  cases b <;> simp [reserve,zeros]

variable {p : CTS.Program}

theorem independent (i : Fin p.size) (s : Nat) (w : Word) :
    (plan p i s w).map Prod.fst=weights p i s w.length ∧
    (invert (plan p i s w)).map Prod.snd=w := by
  induction w generalizing i s with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    obtain ⟨u,v⟩ := ih (Tag.next (p:=p) i) (s*radix (p.rules i))
    simp only [plan,List.length_cons,weights,invert,List.map_cons,u,v,Bool.not_not,and_self]

theorem packed (i : Fin p.size) (s : Nat) (w : Word) :
    sum (invert (plan p i s w))=s*binary (expanded p i w) := by
  induction w generalizing i s with
  | nil => simp [plan,invert,sum,expanded,binary]
  | cons b w ih =>
    simp only [plan,invert,sum,Bool.not_not,ih,expanded,joined,(reserved _ _).1,
      (reserved _ _).2,Nat.mul_add,radix,Nat.mul_assoc]
    cases b <;> simp

theorem contents (p : CTS.Program) (i : Fin p.size) (w : Word) :
    pending p i w=binary (expanded p i w) := by
  rw [pending,lane,data,packed,Nat.one_mul]

theorem arrives (x : Row) (j : Int) (p : CTS.Program) (i : Fin p.size) (w : Word) :
    Arrival (signal x j (data p i w)) j 24 .low (age (data p i w)+3060*pending p i w) := by
  have h := (flip (data p i w)).2.1
  rw [pending,lane,←show bound (data p i w)-sum (data p i w)=sum (invert (data p i w)) by omega]
  exact Delay.arrives _ _ _

end Rule30.TrackSpool.Quotient.Delay.Order
