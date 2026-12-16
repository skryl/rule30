import Rule30.PentaShadePad

namespace Rule30.Penta.Shade
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
open Veil (Key R rank period base)
set_option Elab.async false
variable {w z v : Word} {k i j s m t n : Nat} {p : CTS.Program} {q : Panel}

/-- Pointwise exclusive-or, truncating to the shorter list. -/
def xor : Word → Word → Word
  | b::u,d::v => (b ^^ d)::xor u v
  | _,_ => []

theorem xorLength (l : w.length=z.length) :
    (xor w z).length=w.length := by
  induction w generalizing z with
  | nil => cases z <;> rfl
  | cons b w ih =>
    cases z with
    | nil => simp at l
    | cons d z =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      rw [xor,List.length_cons,List.length_cons,ih l]

theorem xorUndo (l : w.length=z.length) : xor w (xor w z)=z := by
  induction w generalizing z with
  | nil => cases z <;> simp_all [xor]
  | cons b w ih =>
    cases z with
    | nil => simp at l
    | cons d z =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      rw [xor,xor,ih l,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

def body : Word → Nat
  | [] => 0
  | d::v => (if d then 4 else 6)+8*body v

theorem bodyUnique (e : body w=body z) : w=z := by
  induction w generalizing z with
  | nil =>
    cases z with
    | nil => rfl
    | cons b z => rw [body,body] at e;split at e <;> omega
  | cons b w ih =>
    cases z with
    | nil => rw [body,body] at e;split at e <;> omega
    | cons d z =>
      rw [body,body] at e
      cases b <;> cases d <;> simp at e ⊢ <;> first | omega | exact ih (by omega)

theorem encrypted {M : Key} (l : w.length=z.length) (f : ∀i, z[i]?=some (M i) ∨ z.length≤i) :
    Veil.paint 0 M w=body (xor w z) := by
  induction w generalizing z M with
  | nil => cases z <;> rfl
  | cons b w ih =>
    cases z with
    | nil => simp at l
    | cons d z =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      have first : d=M 0 := by simpa using f 0
      have rest : ∀i,z[i]?=some (Veil.tail M i) ∨ z.length≤i :=
        fun i => by simpa [Veil.tail] using f (i+1)
      rw [Veil.paint,Veil.digit,if_pos rfl,Nat.zero_sub,ih l rest,xor,body,←first]
      cases b <;> cases d <;> rfl

def exposed (k : Nat) (u : Word) := 8^k*(body u+2)

theorem exposedUnique (e : exposed k w=exposed k z) : w=z := by
  have h := Nat.eq_of_mul_eq_mul_left (show 0<8^k by exact Nat.pow_pos (by decide)) e
  exact bodyUnique (Nat.add_right_cancel h)

end Rule30.Penta.Shade
