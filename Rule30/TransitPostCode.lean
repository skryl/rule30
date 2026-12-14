import Rule30.TransitLagWrite

/-!
A change of digital coordinates, applied to different physical times
of a register whose words are indexed by their original loading phase.
The phase is an input to the encoder. It does not select readout times.
-/
namespace Rule30.Transit.Post
open Arithmetic (Tape Transform Agree Unitriangular)
open Ruler.Tapped.Flow (Bits Digital word bit dial bit_word)

def decode (f : Bits) (w : Tape) (n : Nat) := dial f (word w n) n

/-- The first i+1 raw bits suffice to read bit i in the new coordinates. -/
def convert (f g : Bits) : Transform :=
  fun w i => g (decode f w (i+1)) i

variable {f g h : Bits} {w v : Tape} {n i : Nat}

theorem decode.reads (p : Digital f) (w : Tape) (n : Nat) :
    Agree n (f (decode f w n)) w :=
  fun _ lt => (p.reads _ _ _ lt).trans (bit_word _ lt)

theorem decode.current (p : Digital f) (n k : Nat) : decode f (f k) n=k%2^n :=
  p.inverse _ k n (fun _ lt => (bit_word _ lt).symm)

theorem decode.same (f : Bits) (e : Agree n w v) : decode f w n=decode f v n := by
  have a : word w n=word v n := by
    unfold word
    congr 1
    funext j
    exact e _ j.isLt
  rw [decode,decode,a]

theorem decode.next (p : Digital f) (w : Tape) (i : Nat) :
    decode f w (i+1) =
      if f (decode f w i) i=w i then decode f w i else decode f w i+2^i := by
  have e : dial f (word w (i+1)) i=decode f w i := by
    have a := p.inverse (word w i) (dial f (word w (i+1)) i) i
      (fun j lt => (p.reads _ _ j lt).trans
        ((bit_word w (show j<i+1 by omega)).trans (bit_word w lt).symm))
    rw [Nat.mod_eq_of_lt (Ruler.Tapped.Flow.small ..)] at a
    exact a.symm
  rw [decode,dial,bit_word _ (Nat.lt_succ_self _),e]

theorem convert.spec (p : Digital f) (q : Digital g) (k : Nat) :
    convert f g (f k)=g k := by
  funext i
  rw [convert,decode.current p,q.reduced (Nat.lt_succ_self i)]

theorem convert.bit (p : Digital f) (q : Digital g) (w : Tape) (i : Nat) :
    convert f g w i=(w i ^^ (f (decode f w i) i ^^ g (decode f w i) i)) := by
  rw [convert,decode.next p]
  split
  next e => simp [e,← Bool.xor_assoc]
  next e =>
    rw [q]
    exact (show ∀ a b c : Bool, a≠b → (!c)=(b ^^ (a ^^ c)) by decide) _ _ _ e

theorem convert.unit (p : Digital f) (q : Digital g) : Unitriangular (convert f g) := by
  intro u v j e
  rw [convert.bit p q,convert.bit p q,decode.same f e]
  exact (show ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c))=(a ^^ b) by decide) _ _ _

theorem convert.compose (p : Digital f) (q : Digital g) (r : Digital h) (w : Tape) :
    convert g h (convert f g w)=convert f h w := by
  funext i
  let k := decode f w (i+1)
  have e : Agree (i+1) (f k) w := decode.reads p _ _
  have u := (convert.unit q r).preserve ((convert.unit p q).preserve e) i (by omega)
  rw [← u,← (convert.unit p r).preserve e i (by omega),convert.spec p q,
    convert.spec q r,convert.spec p r]

theorem convert.undo (p : Digital f) (q : Digital g) (w : Tape) :
    convert g f (convert f g w)=w := by
  rw [convert.compose p q p]
  funext i
  simp [convert.bit p p]

end Rule30.Transit.Post
