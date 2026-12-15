import Rule30.CompassGrowthCounterRaceShortenDrain

/-!
Every X debit follows the changed amount, even though the
physical row still has the original lower continuation.
Only the scout's presence matters during this interval.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo.Shorten
variable {p k i y : Nat} {z : Row}

theorem afterLaunch (p k i : Nat) : launch p 2<date p 2 k i := by
  unfold launch date visit refill;omega

theorem fromBoot (p i : Nat) (l : 13≤k) :
    position p k (date p 2 k i)=readAt k i := by
  rw [position,if_neg (Nat.not_le_of_lt (afterLaunch p k i)),readAt,if_neg (by omega)]
  rw [show date p 2 k i-launch p 2=153+143*(k/13)+143*i by
    unfold date launch visit refill;omega]

theorem payment (p : Nat) (b : i<k/13) (z : Row) :
    issue (Sum.back p k i).pc 0 (position p k (date p 2 k i)) z=Chase.pay p k i := by
  rw [←Chase.payment (z:=z) b,issue,Chase.issue,fromBoot p i (by omega),
    sees (by omega),Chase.sees (by omega)]

theorem Covers.boot (a : Covers p k z) (l : 13≤k) (q : hit (phase k)=false) :
    Mark p k z (date p 2 k 0) (Sum.back p k 0).pc := by
  have f := a.order (Nat.le_refl _)
  rw [if_pos rfl,if_neg (by omega),q,if_neg (by decide)] at f
  exact (a.down l (Nat.le_refl _)).next a l f
    (by unfold valid launch visit;rw [if_neg (by omega),if_neg (by omega)];decide)
    (by unfold date refill visit;omega)

theorem give (a : Covers p k z) (b : i<k/13)
    (f : Mark p k z (date p 2 k i) (Sum.back p k i).pc) :
    Mark p k z (date p 2 k i+1) (Sum.give p k i).pc := by
  exact f.next a (by omega) (payment p b _)
    (by have e := afterLaunch p k i
        rw [valid,if_neg (by omega),if_neg (by omega)]
        split <;> decide) rfl

theorem Covers.back (a : Covers p k z) (l : 13≤k) (q : hit (phase k)=false)
    (b : i≤k/13) : Mark p k z (date p 2 k i) (Sum.back p k i).pc := by
  induction i with
  | zero => exact a.boot l q
  | succ i ih =>
    have f := Shorten.give a (i:=i) (by omega) (ih (by omega))
    have g : issue (Sum.give p k i).pc 0 (position p k (date p 2 k i+1))
        (run z (date p 2 k i+1))=Chase.go (Sum.back p k (i+1)).pc 142 := by
      simp [issue,Chase.route,Sum.give,Sum.back,Feedback.next]
    exact f.next a l g
      (by have e := afterLaunch p k i
          rw [valid,if_neg (by omega),if_neg (by omega)]
          decide)
      (by unfold date visit;omega)

theorem correction (p : Nat) (z : Row) (l : 13≤k) :
    issue (Sum.back p k (k/13)).pc 0 (position p k (date p 2 k (k/13))) z=
      Chase.fix (phase k) (phase (k/13)) := by
  rw [issue,fromBoot _ _ l,sees (Nat.le_refl _),decide_eq_true rfl]
  simp only [Sum.back,if_neg (show k/13≠0 by omega),Chase.route,if_true]

def Trace (p k : Nat) (z : Row) :=
  (∀ i≤p,Mark p k z (Cancel.meet i) (.check (idx p i))) ∧
  (∀ i≤k,Mark p k z (visit p (2+i)) (drain p k i).pc) ∧
  (∀ i<k,(i+1)%13=0 → Mark p k z (visit p (2+i)+1) .upX) ∧
  (∀ i≤k/13,Mark p k z (date p 2 k i) (Sum.back p k i).pc) ∧
  (∀ i<k/13,Mark p k z (date p 2 k i+1) (Sum.give p k i).pc) ∧
  (let t := date p 2 k (k/13)
   let w := travel (Solo.initial p) z t
   issue w.pc w.save w.head (run z t)=Chase.fix (phase k) (phase (k/13)))

theorem Covers.trace (a : Covers p k z) (l : 13≤k) (q : hit (phase k)=false) : Trace p k z := by
  refine ⟨fun _ b => a.test l b,fun _ b => a.down l b,?_,fun _ b => a.back l q b,
    fun _ b => give a b (a.back l q (by omega)),?_⟩
  · intro i b g
    have f := a.order (i:=i) (by omega)
    rw [if_neg (by omega),if_pos g] at f
    exact (a.down l (by omega)).next a l f
      (by unfold valid launch visit;split <;> simp <;> omega) rfl
  dsimp only
  rw [a.back l q (Nat.le_refl _)]
  exact correction _ _ l

theorem twoCells (p : Nat) (h : k<y) (l : 13≤k) (q : hit (phase k)=false) :
    Trace p k (cut p y k) := (covers p h).trace l q

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo.Shorten
