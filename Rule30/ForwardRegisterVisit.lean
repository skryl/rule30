import Rule30.ForwardRegisterProgram

/-!
The full lower truth table, including both old target values,
occurs on each individual run with a valid stem. In particular,
for any designated input there are later visits at which only
that logical input differs and the new target reverses.
-/
namespace Rule30.ForwardRegister
open RingScan
open Arithmetic (Agree)
open Ruler.Tapped.Flow (word bit_word dial)
open Transit.Integrals (flip)

namespace Board

def Seen (b : Board) (g k : Nat) (v : Tape) (x : Bool) :=
  Agree b.n (b.low (b.load g k)) v ∧ b.load g k b.u=x ∧
    b.origin (k+1) b.u=(x ^^ b.test b.n v)

def withOld (b : Board) (v : Tape) (x : Bool) : Tape :=
  fun j => if j=b.n then x else v j

def slot (b : Board) (v : Tape) (x : Bool) (a : Nat) :=
  dial b.flow (word (b.withOld v x) (b.n+1)) (b.n+1) + 2^(b.n+1)*a

variable {b : Board}

theorem late (b : Board) (v : Tape) (x : Bool) (a : Nat) : a≤b.slot v x a := by
  have c := Nat.mul_le_mul_right a (Nat.two_pow_pos (b.n+1))
  rw [Nat.one_mul] at c
  unfold slot
  omega

theorem Valid.dialed (h : b.Valid) (v : Tape) (x : Bool) (a : Nat) :
    Agree (b.n+1) (b.flow (b.slot v x a)) (b.withOld v x) := by
  intro j r
  rw [slot,h.digital.stable r,h.digital.reads _ _ j r,bit_word _ r]

end Board

namespace Clock
variable {b : Board} {g k : Nat} {y : Tape}

theorem every (h : Clock b g) (v : Tape) (x : Bool) (a : Nat) :
    b.Seen g (b.slot v x a) v x := by
  let k := b.slot v x a
  have d := h.valid.dialed v x a
  have c : b.flow k b.n=x := (d _ (Nat.lt_succ_self _)).trans (if_pos rfl)
  have r : Agree b.n (b.flow k) v :=
    fun j l => (d j (by omega)).trans (if_neg (Nat.ne_of_lt l))
  have l := h.returned k
  have w : b.test b.n v=(b.flow k b.n ^^ b.flow (k+1) b.n) := by
    rw [Board.test,←Transit.Lag.lookup.low b.flow b.flow b.n _ _ r,
      Transit.Lag.lookup.toggles h.valid.digital h.valid.digital]
    rfl
  refine ⟨fun j e => (l.1 j e).trans (r j e),(l.2 0 (by unfold Board.W;omega)).trans c,?_⟩
  rw [w,c,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  rfl

theorem sensitive (h : Clock b g) {j : Nat} (r : j<b.n) (x : Bool) :
    ∃ v, ∀ a,
      let k := b.slot v x a
      let w := flip v j
      let l := b.slot w x a
      b.Seen g k v x ∧ b.Seen g l w x ∧ b.origin (l+1) b.u=(!b.origin (k+1) b.u) := by
  obtain ⟨v,e⟩ := Transit.Lag.essential (h.valid.odd b.n) r
  refine ⟨v,fun a => ?_⟩
  have c := h.every v x a
  have d := h.every (flip v j) x a
  refine ⟨c,d,?_⟩
  rw [c.2.2,d.2.2]
  exact (show ∀ x u w : Bool, (u ^^ w)=true → (x ^^ w)=(!(x ^^ u)) by decide)
    _ _ _ e

theorem preserved (h : Clock b g) (e : b.Stem y k) (r : y b.u=b.origin k b.u)
    (t : Nat) : steps y t b.u=steps (b.origin k) t b.u := by
  have := h.valid.base
  rw [ForwardQuarter.delta e (by omega),r,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

theorem often (h : Clock b g) (e : b.Loaded g y k) (v : Tape) (x : Bool) (a : Nat) :
    ∃ j≥a, let z := steps y (b.P*j)
           Agree b.n (b.low z) v ∧ z b.u=x ∧
           b.write g z b.u=(x ^^ b.test b.n v) ∧ steps z b.P b.u=(x ^^ b.test b.n v) := by
  let s := y b.u ^^ b.load g k b.u
  let l := b.slot v (s ^^ x) (k+a)
  let j := l-k
  have r : k+a≤l := b.late _ _ _
  have w : k+j=l := Nat.add_sub_of_le (by omega)
  have d : b.Seen g l v (s ^^ x) := h.every _ _ _
  have o : steps (b.load g k) (b.P*j)=b.load g l := by
    rw [←w,Board.load,Board.load,ForwardQuarter.commute]
    unfold Board.origin ForwardQuarter.visit
    rw [Nat.mul_add,steps_add]
  let z := steps y (b.P*j)
  have p : b.Loaded g z l := w ▸ e.repeat j
  have c : Agree b.n (b.low z) v :=
    fun i t => (p _ (Nat.le_sub_one_of_lt (h.valid.lt t))).trans (d.1 _ t)
  have f : z b.u=x := by
    have := h.valid.base
    rw [show z=steps y (b.P*j) from rfl,ForwardQuarter.delta (x:=b.load g k) e (by omega),
      o,d.2.1]
    exact (show ∀ l r x : Bool, (l ^^ (r ^^ ((l ^^ r) ^^ x)))=x by decide) _ _ _
  have q : b.write g z b.u=(x ^^ b.test b.n v) := by
    rw [h.first p,f,Board.test,Transit.Lag.lookup.low _ _ _ _ _ c]
  exact ⟨j,by omega,c,f,q,((h.reload p).2 0 (by unfold Board.W;omega)).trans q⟩

end Clock
end Rule30.ForwardRegister
