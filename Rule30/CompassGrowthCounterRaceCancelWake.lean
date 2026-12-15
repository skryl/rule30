import Rule30.CompassGrowthCounterRaceCancelCode

/-!
A second physical launch can originate in the negative input half.
One initial bit, independent of Y, reverses the leading zero of
the detector at any chosen later phase-eight visit. On a mismatch
the earlier report wins unchanged. No intervention is made during
the orbit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
open Queue.Flare (lit)
open Stop (detector)

def wake (x d : Nat) := meet x+38+11*d
def channel (x d : Nat) : Int := -2-↑(wake x d)
def armed (x y d : Nat) := reversed (seed x y) (channel x d)

variable {x y d t : Nat}

theorem front (x y d t : Nat) :
    Rightmost (run (armed x y d) t) (run (seed x y) t) (channel x d+↑t) := by
  apply Rightmost.after
  constructor
  · rw [armed,reversed,Growth.replace,if_pos rfl];simp
  intro j h
  rw [armed,reversed,Growth.replace,if_neg (by omega)]

theorem earlier (l : t<wake x d) :
    lit (run (armed x y d) t) ↔ lit (run (seed x y) t) := by
  have a := (front x y d t).2
  rw [lit,lit,a _ (by unfold channel;omega),a _ (by unfold channel;omega),
    a _ (by unfold channel;omega),a _ (by unfold channel;omega)]

theorem fresh (x d : Nat) : Queue.Flare.first (armed x x d) (wake x d) := by
  refine ⟨?_,fun t l p => silent x ⟨_,(Stop.fires _).mpr ((earlier l).mp p)⟩⟩
  have q := (caught x (38+11*d)).1
  rw [observed,←run_add,←Nat.add_assoc,show meet x+38+11*d=wake x d by rfl,
    show (3+(38+11*d))%11=8 by omega] at q
  have g := front x x d (wake x d)
  rw [show channel x d+↑(wake x d)= -2 by unfold channel;omega] at g
  have a := g.1
  rw [q _ (by decide)] at a
  have f := g.2
  rw [lit,f (-1) (by decide),f 0 (by decide),f 1 (by decide),q _ (by decide),q _ (by decide),q _ (by decide)]
  exact ⟨(by decide +kernel : ∀ b : Bool,
    b≠Queue.Flare.bit (color 8+(-2-6)) → b=false) _ a,by decide +kernel⟩

theorem still (x d : Nat) {m : Nat} (l : m≤d) :
    let z := run (armed x x d) (meet x+7+11*m)
    z 8=false ∧ z 9=false ∧ z 10=false := by
  have u := (front x x d (meet x+7+11*m)).2
  have g := recurring (caught x) m
  rw [observed,←run_add,←Nat.add_assoc] at g
  dsimp only
  rw [u _ (by unfold channel wake;omega),u _ (by unfold channel wake;omega),
    u _ (by unfold channel wake;omega)]
  exact ⟨g.one,g.two,g.three⟩

theorem unchanged (h : Queue.Flare.first (seed x y) t) (l : t<wake x d) :
    Queue.Flare.first (armed x y d) t :=
  ⟨(earlier l).mpr h.1,fun s p f => h.2 _ p ((earlier (by omega)).mp f)⟩

theorem scheduled (x y d : Nat) :
    Queue.Flare.first (armed x y d)
      (if x=y then wake x d else if x<y then meet x+34 else meet y+23) := by
  by_cases h : x=y
  · subst y
    rw [if_pos rfl];exact fresh _ _
  rw [if_neg h]
  by_cases f : x<y
  · rw [if_pos f];exact unchanged (xWins f) (by unfold wake;omega)
  rw [if_neg f]
  exact unchanged (yWins (by omega)) (by unfold wake meet base;omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
