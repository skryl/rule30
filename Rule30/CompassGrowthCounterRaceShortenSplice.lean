import Rule30.CompassGrowthCounterRaceShortenMoving

/-!
A one-site replacement at the moving probe can also be
analysed by pulling it back through the earlier rows. The
pullback is used only for the proof. The executable
intervention can flip a single current bit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo.Shorten
open Quick.Seven.Library.Steer.Back (repair restore)

variable {p k y n t : Nat} {z w : Row} {j : Int}

theorem fromHigh (h : ∀ i≥tip p k-1,z i=row p k i) : Covers p k z := by
  intro t i l
  apply light_cone
  exact fun _ _ _ => h _ (by omega)

theorem backwards {b : Int} (v : ∀ i>b,z i=row p k i)
    (l : ∀ i≥tip p k-1+↑t,run z t i=run (row p k) t i) :
    Covers p k z := by
  apply fromHigh
  intro i f
  by_cases q : z=row p k
  · rw [q]
  obtain ⟨u,h⟩ := exists_rightmost q v
  by_cases g : u<i
  · exact h.2 i g
  exact False.elim ((h.after t).1 (l _ (by omega)))

def single (p y n : Nat) :=
  let k := small n
  repair (row p y) (moment p k) (location k) (overwrite (run (row p y) (moment p k)) (distance k))

theorem restored (p y n : Nat) :
    let k := small n
    let t := moment p k
    run (single p y n) t=overwrite (run (row p y) t) (distance k) ∧
    ∀ u≤t,∀ j>location k-↑t+↑u,run (single p y n) u j=run (row p y) u j := by
  apply restore
  intro j l
  rw [overwrite,Growth.replace,if_neg (by unfold location at l;omega)]

theorem both (p : Nat) (h : small n<y) :
    Covers p (small n) (single p y n) ∧
    Rightmost (single p y n) (row p y) (tip p (small n)) := by
  have q := coords p (small n) (by unfold small;omega)
  have v (i : Int) (l : tip p (small n)<i) : single p y n i=row p y i :=
    (restored p y n).2 0 (Nat.zero_le _) _ (by omega)
  have b : Covers p (small n) (single p y n) := by
    apply backwards (b:=tip p (small n)) (t:=moment p (small n))
    · exact fun i l => (v _ l).trans ((initial p h).2 _ l).symm
    intro i l
    rw [(restored p y n).1,←near p h _ (by omega),covers p h _ _ l]
  refine ⟨b,?_,v⟩
  have f := b 0 (tip p (small n)) (by omega)
  rw [run,run] at f
  rw [f];exact (initial p h).1

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo.Shorten
