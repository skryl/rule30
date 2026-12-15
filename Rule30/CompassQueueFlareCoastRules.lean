import Rule30.CompassQueueFlareCoast

/-! A forbidden prefix can be extended in space, checked one
tick later, or checked one tick earlier. In the last case two
extra bits determine the old word uniquely. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coast
open Center.Reverse (word)
open Watched.Control.Motion.Vault.Ray (hop)
open Ruler (frame)

variable {M : Plate} {i w u v z : Nat}

theorem split (f : ∀ b : Fin 2,Bad M i (w+1) u v (z+2^w*b.val)) : Bad M i w u v z := by
  intro x r p A B t a d e g h
  obtain ⟨b,k⟩ := extension (frame x t) r w 1
  rw [h] at k
  exact f b x r p A B t a d e g k

theorem next (l : 0<v)
    (f : ∀ b : Fin 4,Bad M (M.future i) w (u+1) (v-1) (hop (z+2^w*b.val)%2^w)) :
    Bad M i w u v z := by
  intro x r p A B t a d e g h
  obtain ⟨b,k⟩ := extension (frame x t) r w 2
  rw [h] at k
  apply f b x r p A B (t+1) a (by omega) (by omega)
  · rw [Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one,←Int.add_assoc,M.advance,g]
  rw [forward,k]

theorem prev (l : 0<u) (y : Fin 4 → Nat)
    (f : ∀ b : Fin 4, y b>>>w=b.val ∧ hop (y b)%2^w=z ∧
      Bad M (M.past i) (w+2) (u-1) (v+1) (y b)) : Bad M i w u v z := by
  intro x r p A B t a d e g h
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨b,k⟩ := extension (frame x t) r w 2
    have m : word (frame x t) r (w+2)>>>w=b.val := by
      rw [k,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt (Center.Reverse.short ..),Nat.zero_add]
    rw [forward] at h
    apply (f b).2.2 x r p A B t a (by omega) (by omega)
    · rw [←g,←M.back,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one,
        ←Int.add_assoc,Int.add_sub_cancel]
    exact inject (m.trans (f b).1.symm) (h.trans (f b).2.1.symm)

structure Entry where
  phase : Nat
  width : Nat
  before : Nat
  after : Nat
  bits : Nat

def Entry.ok (q : Entry) (M : Plate) := Bad M q.phase q.width q.before q.after q.bits

def Entry.fits (q : Entry) (i w u v z : Nat) : Bool :=
  q.phase==i && decide (q.width≤w) && decide (q.before≤u) &&
    decide (q.after≤v) && z%2^q.width==q.bits

theorem Entry.apply {q : Entry} (h : q.ok M) (e : q.fits i w u v z=true) : Bad M i w u v z := by
  simp only [fits,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  intro x r p A B t a d b g c
  apply h x r p A B t a (by omega) (by omega) (by omega)
  rw [←trimmed _ _ e.1.1.1.2,c,e.2]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coast
