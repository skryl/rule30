import Rule30.DoubleTapePentFlashCode
import Rule30.DoubleTapePentDrive

/-!
Any input literal can be set on the existing physical pin at
tick 533. The new label has its ordinary detector at tick 1053,
even when the pin is changed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash
open Two.Feedback
set_option Elab.async false

def binary (p : Stream) := ∀ i,∃ b,p i=literal b

variable {x y : Row} {q s : State} {p : Stream} {a b : Bool} {i n t u : Nat}

theorem set_pin (d : Down x ((literal a).make y)) (h : Mode x s) (b : Bool) :
    (literal b).device.Live (exposed (Word.write x b)) (supply 434 y) (label s) := by
  have e := pin (b:=a) d h
  have l := Loop.released (p:=literal a) d h
  by_cases z : b=a
  · subst b
    have eq : Word.write x a=run x 533 := by
      funext j
      rw [Word.write]
      split
      · subst j;exact e.symm
      rfl
    rw [eq,←atPort]
    exact l
  have eq : Word.write x b=changed x := by
    funext j
    rw [Word.write,changed,Recurrent.toggle]
    split
    · subst j;rw [e];cases a <;> cases b <;> simp_all
    rfl
  rw [eq,←altered,show b=(!a) by cases a <;> cases b <;> simp_all]
  unfold literal at l
  exact l.front.2

theorem lit (d : Down x ((literal a).make y)) (h : Mode x s) (b : Bool) :
    Seen 5 (run (Word.write x b) 520) (label (Five.act b (label s))) := by
  have z := (literal b).device.run (set_pin d h b)
  have e : Five.Held (Recurrent.frame (exposed (Word.write x b)) 5)
      (supply (drift 5) y) (encode (label (Five.act b (label s)))) := by
    rw [←literal_next,Loop.next,encode_decode]
    exact z
  have v := opening (q:=label (Five.act b (label s))) e
  rw [Three.Cards.recurrent_after,Five.Guarded.after_after] at v
  have c : Five.Guarded.after (exposed (Word.write x b)) (13*5+455) (19*5+611)=
      Five.Guarded.after (Word.write x b) 520 (520+drift 5) := by
    funext j
    unfold exposed
    rw [Five.Guarded.after,Five.Guarded.after,shift,shift,Ruler.frame,Ruler.frame,
      Recurrent.translate]
    congr 1 <;> unfold drift <;> omega
  rw [c] at v
  exact seen v

theorem approaching (m : binary p) (r : Ready p n i (run x u) s)
    (le : i≤n) (lt : t<u) (room : u≤t+3326) : ¬(alarm 5 q).fires (run x t) := by
  by_cases e : i<n
  · obtain ⟨a,w⟩ := m i
    have d := r.current e
    rw [w] at d
    have v := emitted (v:=literal a) d r.2 (k:=5) rfl
    rw [←run_add,show elapsed 5=1053 by rfl] at v
    exact fun z => absurd ((v.window (by omega) (by omega)).mp z).1 (by omega)
  rw [show i=n by omega] at r
  exact exclude r.end (by omega)

theorem lit_read (m : binary p) (r : Ready p n i x s) (le : i<n)
    (f : p i=literal a) (b : Bool) (lt : t<5668) :
    (alarm 5 q).fires (run (Word.write x b) t) ↔ t=520 ∧ label (Five.act b (label s))=q := by
  have d := r.current le
  rw [f] at d
  by_cases e : t≤4899
  · exact (lit d r.2 b).window (by omega) e
  have h : Ready p n (i+1) (run (Word.write x b) 5668) (label (Five.act b (label s))) :=
    Word.written (a:=a) d r.2 b
  exact iff_of_false (approaching m h le lt (by omega)) (by omega)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash
