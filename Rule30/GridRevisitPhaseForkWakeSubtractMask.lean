import Rule30.LampStopBorrowTriplePacket
import Rule30.LampStopBorrowRoute

/-!
A four-bit set tracks possible values of a diagonal pair.
Applying all inputs in one set to all states in another gives
a sound overestimate even if neighboring pairs are correlated.
A successful certificate fixes every trimmed digit of a line
without imposing any eastern boundary condition.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Mask
open LampStop.Borrow
open LampStop.Borrow.Triple
open Diagonal (Digit send)
set_option maxHeartbeats 5000000
set_option maxRecDepth 4500

abbrev Set := Fin 16
def has (u : Set) (x : Digit) := u.val.testBit (2*x.1.toNat+x.2.toNat)
def bit (x : Digit) : Set := ⟨(2^(2*x.1.toNat+x.2.toNat))%16,by omega⟩

/-- Row v and column u of the pair transition table, four bits per entry. -/
def table :=
  0xffffffb3fefefcb0ffbbf5b1eeaae4a0fff7ffb3fef6dc90f7b3d591e6a2c480ffffffb3fefefcb0ffbbf5b1eeaae4a0fff7ffb3fef6dc90f7b3d591e6a2c480ffffffb3fefefcb0ffbbf5b1eeaae4a0fff7ffb3fef6dc90f7b3d591e6a2c480ffffff33fcfcfc30fdb97531eca86420fe76ba32dc5498100000000000000000

def mix (u v : Set) : Set := ⟨(table >>> (4*(u.val+16*v.val)))%16,by omega⟩
def sole (u : Set) := u.val=1 || u.val=2 || u.val=4 || u.val=8 || u.val=12
def toDigit (u : Set) : Digit := (decide (4≤u.val),decide (u.val=2))
def step (u : Set) : List Set → List Set
  | [] => []
  | v::s => mix u v :: step (mix u v) s
def after (s : List Set) : List Digit → List Set
  | [] => s
  | d::w => after (step (bit d) s) w
def Covers : List Set → List Digit → Prop
  | [],[] => True
  | m::s,d::w => has m d=true ∧ Covers s w
  | _,_ => False

theorem sound : ∀u v : Set,∀a b c d : Bool,
    has u (a,b)=true → has v (c,d)=true → has (mix u v) (send (a,b) (c,d))=true := by
  decide +kernel

theorem single (d : Digit) : has (bit d) d=true := by
  rcases d with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem unique : ∀u : Set,∀a b : Bool,
    has u (a,b)=true → sole u=true → (a,!a && b)=toDigit u := by
  decide +kernel

variable {u : Set} {d : Digit} {s : List Set} {w : List Digit}

theorem Covers.step (h : Covers s w) (a : has u d=true) :
    Covers (Mask.step u s) (advance d w) := by
  induction s generalizing u d w with
  | nil => cases w with
    | nil => trivial
    | cons => contradiction
  | cons m s ih =>
    cases w with
    | nil => contradiction
    | cons q w =>
      have z := sound u m d.1 d.2 q.1 q.2 a h.1
      exact ⟨z,ih h.2 z⟩

theorem Covers.after (h : Covers s w) (v : List Digit) :
    Covers (Mask.after s v) (process w v) := by
  induction v generalizing s w with
  | nil => exact h
  | cons d v ih => exact ih (h.step (single d))

theorem Covers.trim (h : Covers s w) (a : s.all sole=true) :
    Triple.trim w=s.map toDigit := by
  induction s generalizing w with
  | nil => cases w with
    | nil => rfl
    | cons => contradiction
  | cons m s ih =>
    cases w with
    | nil => contradiction
    | cons q w =>
      rw [List.all_cons,Bool.and_eq_true] at a
      change (q.1,!q.1 && q.2)::Triple.trim w=toDigit m::s.map toDigit
      rw [unique m q.1 q.2 h.1 a.1,ih h.2 a.2]

def initial (g : Bool) := bit (false,g)::List.replicate 8 (15:Set)

theorem unconstrained (x : Row) (j : Int) (t n : Nat) :
    Covers (List.replicate n 15) (line x j t n) := by
  induction n generalizing j t with
  | zero => trivial
  | succ n ih =>
    rw [line,List.replicate_succ]
    have e : ∀a b : Bool, has 15 (a,b)=true := by decide
    exact ⟨e _ _,ih _ _⟩

def check (g : Bool) (u v : List Digit) :=
  let z := after (initial g) u
  z.all sole && decide (z.map toDigit=v)

theorem pass {x : Row} {j : Int} {g : Bool} {f u v : List Digit}
    (h : Port x j g (u++v)) (a : check g u f=true) :
    Reads x (j-1) u.length v ∧ trim (line x j u.length 9)=f := by
  have z : Covers (initial g) (line x j 0 9) := by
    rw [line,h.live]
    exact ⟨single _,unconstrained _ _ _ _⟩
  obtain ⟨e,r⟩ := follow (n:=9) u v h.data
  rw [Nat.zero_add] at e r
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at a
  rw [e,(z.after u).trim a.1]
  exact ⟨r,a.2⟩

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Mask
