import Rule30.CyclicScanShuttleWord

/-! The two stationary bits store the current head and the polarity of
the other blocks. Controls depend only on position and adjacent taps in
the initial mask, and repeat unchanged on all later passes. -/
namespace Rule30.CyclicScan.Shuttle.Queue
open ForwardLoom.Braid
open Twin (Bits Update)
open Routing.Op (LeftEq)
open CTS
set_option Elab.async false

def symbol (v : List Bool) (z : Bits) : Nat → Bool
  | 0 => z.2
  | i+1 => tap v i ^^ z.1

theorem nth (v : List Bool) (z : Bits) (i : Nat) (l : i<(letters v z).length) :
    (letters v z)[i]=symbol v z i := by
  cases i with
  | zero => rfl
  | succ i =>
    have h : i≤v.length := by rw [size,span] at l;omega
    unfold letters at l ⊢
    rw [List.getElem_cons_succ,symbol,tap]
    by_cases t : i<v.length
    · simp [List.getElem_append_left (show i<(v.map (fun c => c ^^ z.1)).length by simpa),
        List.getElem?_eq_getElem t]
    have q : i=v.length := by omega
    subst i
    simp [List.getElem_append_right,List.getElem?_eq_none (show v.length≤v.length by omega)]

def head (v : List Bool) (z : Bits) (i : Nat) :=
  encode ((letters v z).drop (i+1)) ++ encode (flipped ((letters v z).take i))

theorem before (v : List Bool) (z : Bits) {i : Nat} (l : i<span v) :
    segment (letters v z) i=block (symbol v z i)++head v z i := by
  have g := List.drop_eq_getElem_cons (show i<(letters v z).length by rwa [size])
  rw [nth] at g
  rw [segment,g,head]
  simp [encode]

theorem after (v : List Bool) (z : Bits) {i : Nat} (l : i<span v) :
    segment (letters v z) (i+1)=head v z i++block (!(symbol v z i)) := by
  have g := List.take_succ_eq_append_getElem (show i<(letters v z).length by rwa [size])
  rw [nth] at g
  rw [segment,g,head]
  simp [encode,flipped]

def use (v : List Bool) : Nat → Update
  | 0 => fun z => (!z.2,z.1)
  | 1 => fun z => (!(tap v 0 ^^ z.2),z.1)
  | i+2 => fun z => ((z.1 ^^ tap v i) ^^ tap v (i+1),z.2)

def memory (v : List Bool) (z : Bits) : Nat → Bits
  | 0 => z
  | 1 => (!z.2,z.1)
  | i+2 => (!(tap v i ^^ z.1),!z.2)

theorem action (v : List Bool) (z : Bits) (i : Nat) :
    use v i (memory v z i)=memory v z (i+1) := by
  match i with
  | 0 | 1 => rfl
  | i+2 =>
    rw [use,memory,memory]
    exact congrArg (fun b => (b,!z.2))
      ((show ∀a b c : Bool,((!(a ^^ b) ^^ a) ^^ c)=(!(c ^^ b)) by decide)
        (tap v i) z.1 (tap v (i+1)))

theorem written (v : List Bool) (z : Bits) (i : Nat) :
    (memory v z (i+1)).1=(!(symbol v z i)) := by
  cases i <;> rfl

theorem returned (v : List Bool) (z : Bits) : memory v z (span v)=roll z := by
  rw [span,memory]
  simp [tap,roll,List.getElem?_eq_none (show v.length≤v.length by omega)]

def feed (v : List Bool) : Schedule := fun k => Dual.card (use v (k%span v))

theorem periodic (v : List Bool) : Periodic (feed v) 0 (span v) :=
  ⟨by unfold span;omega,fun _ _ => by rw [feed,feed,Nat.add_mod_right]⟩

theorem issued (v : List Bool) (r : Nat) {k : Nat} (l : k<span v) :
    feed v (span v*r+k)=Dual.card (use v k) := by
  rw [feed,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]

end Rule30.CyclicScan.Shuttle.Queue
