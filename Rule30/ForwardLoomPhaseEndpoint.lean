import Rule30.ForwardLoomPhaseParse

/-! On equal arms the fixed detector qualifies the presence of
a complete raw command at the chosen strobe. If present, it is
the first actual generated mark. -/
namespace Rule30.SparseTag.Tuned
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)
open Duel (raw address)

def command (m n : Nat) (b : Bool) :=
  let c := clock m n b
  ∃ i v,c.parse (c.row (age (Duel.size m n))) (3*i) v=true

variable (m n : Nat) (b : Bool)

theorem admissible : command m n b ↔ m=middle (Duel.size m n) ∧ b=true := by
  unfold command
  dsimp only
  constructor
  · rintro ⟨i,v,h⟩
    exact ((parse m n b i v).mp h).1
  intro h
  exact ⟨_,_,(parse m n b (Duel.index m n) (output (Duel.size m n))).mpr ⟨h,rfl,rfl⟩⟩

theorem qualified : Prefix.alarm.eventually (start m n b) ↔ m≠n ∨ command m n b := by
  rw [exact,Duel.source,admissible]
  by_cases e : m=n
  · subst n
    rw [half]
    simp
  exact iff_of_true (.inl e) (.inl e)

theorem tie : Prefix.alarm.eventually (start m m b) ↔ command m m b := by
  rw [qualified]
  simp

theorem endpoint :
    let c := clock m m true
    let w := raw m m true
    let z := age (Duel.size m m)
    let a := address (Duel.size m m)
    let s := state program w (Duel.index m m)
    Couple.Path target w (Duel.index m m) ∧ Mark s ∧
      z=Focus.Path.elapsed program w (Duel.index m m) ∧
      c.State s z ∧ c.parse (c.row z) a s.tape=true ∧
      c.tap (a+1)+↑(ticks (Duel.size m m))=(plan m m).tap ∧
      opening m m true (plan m m).tap=c.row z (c.tap (a+1)) ∧
      c.row z (c.tap (a+1))=Key.polarity c a := by
  dsimp only
  have g := Focus.Path.reaches (Duel.valid m m true)
  have a : age (Duel.size m m)=Focus.Path.elapsed program (raw m m true) (Duel.index m m) := by
    rw [even,Duel.age]
  have h : (clock m m true).E+age (Duel.size m m)=
      Rotor.Front.Pair.Compass.Queue.launch (address (Duel.size m m)) (Duel.payload m m true) :=
    positive m
  refine ⟨Duel.prior m m true,(Duel.sampled m m true).mpr rfl,a,⟨_,g.1,?_⟩,?_,
    position m m true,seen m m true,?_⟩
  · rw [a];exact g.2
  · rw [Duel.generated]
    exact ((clock m m true).parsed h ..).mpr ⟨rfl,rfl⟩
  exact (Key.head h).mpr rfl

theorem noBoundary (i : Nat) (v : Bits) :
    let c := clock m m false
    c.parse (c.row (age (Duel.size m m))) (3*i) v=false := by
  dsimp only
  apply Bool.eq_false_iff.mpr
  intro h
  cases ((parse m m false i v).mp h).1.2

end Rule30.SparseTag.Tuned
