import Rule30.DoubleRelayRenewBook

/-! One fixed observer for all older words and all restart rules.
A single signal reports either current symbol or literal emptiness. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Renew
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

variable (s : Supply) (f : Route) (z : Bits)

def input := (book s f).input (pack z)
def probe := FiveRead.read (run (input s f z))
def encoder := (book s f).encoder (phases s.later) (phases s.later) parse

theorem firstWord : (book s f).word 0 (pack z)=start s.initial z := by
  have a := (shapes s f 0 0 (some z) (Dial.pos s)).1
  rw [Dial.atTurn,Nat.mul_zero] at a
  change page s f 0 (pack z)=_
  exact a

theorem encoded : (encoder s f).row (start s.initial z)=input s f z := by
  rw [←firstWord s f z]
  exact (book s f).compiled (repeats s f) parse _ (by rw [firstWord];rfl)

theorem common (y : Bits) (j : Int) (l : j< -2 ∨ 31<j) :
    input s f z j=input s f y j := (book s f).common _ _ _ l

theorem faithful (i : Nat) :
    (book s f).source (pack z) i=source s f z i := by
  rw [Badge.Book.source,Badge.Book.initial,firstWord];rfl

theorem events (b : Option Bool) (t : Nat) :
    Badge.report b (probe s f z) t ↔
      ∃ i,t=Mealy.date i ∧ (source s f z i).tape.head?=b := by
  have h := (book s f).events (pack z) b t
  simp only [faithful] at h
  exact h

theorem alarm (t : Nat) :
    Badge.report none (probe s f z) t ↔
      ∃ i,t=Mealy.date i ∧ spin f z (i/phases s.later)=none := by
  rw [events]
  apply exists_congr
  intro i
  have a := empty s f z (i/phases s.later) (i%phases s.later) (Nat.mod_lt _ (Dial.pos s))
  rw [Nat.div_add_mod] at a
  simp only [List.head?_eq_none_iff,←a,CTS.halted]

theorem correct : (∃ t,Badge.report none (probe s f z) t) ↔
    Halts CTS.next CTS.halted (CTS.initial (tag s.later f) (start s.initial z)) := by
  have h := (book s f).correct (pack z)
  rw [Badge.Book.initial,firstWord] at h
  exact h

theorem firstEmpty (k : Nat) :
    let t := Mealy.date (phases s.later*k)
    (Badge.report none (probe s f z) t ∧
      ∀ u,u<t → ¬Badge.report none (probe s f z) u) ↔
        spin f z k=none ∧ ∀ j,j<k → spin f z j≠none := by
  have u := Dial.pos s
  have a (j : Nat) : phases s.later*j/phases s.later=j :=
    (Dial.turn s j 0 u).1
  simp only [alarm,Mealy.date]
  constructor
  · rintro ⟨⟨i,h,e⟩,v⟩
    rw [show i=phases s.later*k by omega,a] at e
    refine ⟨e,?_⟩
    intro j l g
    have w := Nat.mul_lt_mul_of_pos_left l u
    exact v _ (by omega : 19698*(phases s.later*j)+19201<_) ⟨_,rfl,by rwa [a]⟩
  rintro ⟨e,v⟩
  refine ⟨⟨_,rfl,by rwa [a]⟩,?_⟩
  rintro t l ⟨i,h,g⟩
  have w : i/phases s.later<k := by
    rw [Nat.div_lt_iff_lt_mul u,Nat.mul_comm k]
    omega
  exact v _ w g

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Renew
