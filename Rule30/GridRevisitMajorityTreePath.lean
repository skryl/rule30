import Rule30.GridRevisitMajorityTreePlan

/-!
One scheduled observation per leaf. A leaf is reached exactly when cumulative pulse charge matches its date. Earlier leaves have a strict surplus, even when they carry arbitrary data.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Lookup
variable {p v : List Op} {u : Input} {m c : Nat}
variable {d e : Input}

namespace Station

namespace Tree
variable {α β γ : Nat}

variable {r l y : Program} {f : Wire} {z : Bool}

variable {t : List Nat} {fml : Nat → Program}

variable {path : List Nat}

def Allowed : List Nat → List Nat → Prop
  | [],[] => True
  | m::t,i::p => i≤m ∧ Allowed t p
  | _,_ => False

def walk (u : Input) : List Nat → Nat → List Nat
  | [],_ => []
  | m::t,n => vote u n m :: walk u t (child n m t (vote u n m))

def offset : List Nat → List Nat → Nat
  | m::t,i::p => m*(lag t+1)+i*size t+offset t p
  | _,_ => 0

def age : List Nat → List Nat → Nat
  | _::t,i::p => i*(fee t+lag t)+age t p
  | _,_ => 0

def pressure (u : Input) : List Nat → Nat → List Nat → Nat
  | m::t,n,i::p => lag t*vote u n m + i*fee t + pressure u t (child n m t i) p
  | _,_,_ => 0

def index : List Nat → Nat → List Nat → Nat
  | m::t,n,i::p => index t (child n m t i) p
  | _,n,_ => n

theorem visits (t : List Nat) (u : Input) (n : Nat) :
    Allowed t (walk u t n) ∧ index t n (walk u t n)=answer u t n ∧
    pressure u t n (walk u t n)=age t (walk u t n) := by
  induction t generalizing n with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons m t h =>
    specialize h (child n m t (vote u n m))
    refine ⟨⟨Population.bound _ _,h.1⟩,h.2.1,?_⟩
    rw [walk,age,pressure,h.2.2,Nat.mul_add,Nat.mul_comm (lag t),Nat.add_comm _ (vote u n m*fee t)]

theorem timing (a : Allowed t path) :
    13*offset t path=13*lead t+2*age t path ∧
    offset t path+4≤size t ∧ age t path<lag t := by
  induction t generalizing path with
  | nil => cases path with
    | nil => exact ⟨rfl,by decide,by decide⟩
    | cons => exact False.elim a
  | cons m t h =>
    cases path with
    | nil => exact False.elim a
    | cons i p =>
      have y := h a.2
      have b := bounds t
      have l := Nat.mul_le_mul_right (size t) a.1
      have q := Nat.mul_le_mul_left m b.2.1
      rw [offset,lead,size,lag,age,Nat.succ_mul m (size t),
          Nat.mul_add 13 (_+_) (offset t p),Nat.mul_add 13 _ (i*size t),
          Nat.mul_left_comm 13 i,balance,Nat.mul_left_comm i 2]
      have r := Nat.mul_le_mul_left i (show fee t+lag t≤13*size t by have := balance t; omega)
      rw [Nat.mul_left_comm i 13] at r
      rw [Nat.mul_add m (lag t)]
      omega

theorem unique (a : Allowed t path) (b : Allowed t v') (l : offset t path=offset t v') :
    path=v' := by
  induction t generalizing path v' with
  | nil => cases path <;> cases v' <;> first | rfl | contradiction
  | cons m t h =>
    cases path with
    | nil => exact False.elim a
    | cons i p =>
      cases v' with
      | nil => exact False.elim b
      | cons j q =>
        rw [offset,offset] at l
        have y := (timing a.2).2.1
        have z := (timing b.2).2.1
        have eq : i=j := by
          rcases Nat.lt_trichotomy i j with w|w|w
          · have r := Nat.mul_le_mul_right (size t) w
            rw [Nat.succ_mul] at r
            omega
          · exact w
          · have r := Nat.mul_le_mul_right (size t) w
            rw [Nat.succ_mul] at r
            omega
        subst j
        exact congrArg (i::·) (h a.2 b.2 (by omega))

theorem before (a : Allowed t path) (l : offset t path<offset t (walk u t n)) :
    age t path < pressure u t n path := by
  induction t generalizing n path with
  | nil => simp [offset] at l
  | cons m t h =>
    cases path with
    | nil => exact False.elim a
    | cons i p =>
      rw [offset,walk,offset] at l
      rw [age,pressure,Nat.mul_add]
      have y := timing a.2
      have z := timing (visits t u (child n m t (vote u n m))).1
      rcases Nat.lt_trichotomy i (vote u n m) with w|w|w
      · have r := Nat.mul_le_mul_right (lag t) w
        rw [Nat.succ_mul,Nat.mul_comm (vote u n m)] at r
        omega
      · subst i
        have r := h (n:=child n m t (vote u n m)) a.2 (by omega)
        rw [Nat.mul_comm (lag t)]
        omega
      · have r := Nat.mul_le_mul_right (size t) w
        rw [Nat.succ_mul] at r
        omega

end Tree
end Station
end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
