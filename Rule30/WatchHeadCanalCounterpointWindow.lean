import Rule30.WatchHeadCanalCounterpointBlind

/-! The first six settings on 10 can make all later data irrelevant.
The proof allows independent replacement on every site east of the
stated cut on every tick from 454. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint

def preview (n h : Nat) := play (site n) (opening h) (board n true false)
def shortRun (n u : Nat) := play (site n) (early u) (board n false true)
def longRun (n u : Nat) := play (site n) (late u) (board n true false)

structure Tail (n h : Nat) (y : Nat → Row) : Prop where
  before : ∀t<454,y t=preview n h t
  start : ∀i≤site n+4371,y 454 i=preview n h 454 i
  step : ∀t,454≤t → ∀i≤site n+4371,y (t+1) i=Rule30.step (y t) i

theorem previewStep (n h t : Nat) (l : 118≤t) :
    preview n h (t+1)=Rule30.step (preview n h t) := by
  simp only [preview,opening,late,List.take_succ_cons,List.take_zero,play,
    if_neg (by omega : ¬t<82),if_neg (by omega : ¬t+1<82),
    if_neg (by omega : ¬t-82<12),if_neg (by omega : ¬t+1-82<12),
    if_neg (by omega : ¬t-82-12<24),if_neg (by omega : ¬t+1-82-12<24),
    show t+1-82-12-24=t-82-12-24+1 by omega]
  rfl

namespace Tail

variable {n h : Nat} {y : Nat → Row} (g : Tail n h y)
include g

theorem visible (t : Nat) (i : Int) (p : i+↑t≤site n+4825) : y t i=preview n h t i := by
  induction t generalizing i with
  | zero => rw [g.before _ (by decide)]
  | succ t ih =>
    by_cases a : t+1<454
    · rw [g.before _ a]
    by_cases a : t+1=454
    · rw [a];exact g.start _ (by omega)
    rw [g.step _ (by omega) _ (by omega),previewStep _ _ _ (by omega),
      Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem mute (l : h<64) (a : ¬continueWith h) : Prime.Wire.regular n y := by
  obtain ⟨c,d,e⟩ := partialCheck ⟨h,l⟩ a
  dsimp only at c d e
  have r := (checked c (site n)).1
  let k := cost (limit h) (opening h)
  let b := site n+41*↑(limit h).station
  have cut : b+11+↑k≤site n+4825 := by unfold b k;omega
  have up : 454≤k := d
  have base : site n≤b := by unfold b;have := Nat.zero_le (limit h).station;omega
  have p : Locked (preview n h k) b 0 := r.rejected rfl
  have later (j : Nat) : Locked (y (k+j)) b j := by
    induction j with
    | zero =>
      apply p.protect 0
      intro i v
      exact (g.visible k i (by omega)).symm
    | succ j ih =>
      rw [←Nat.add_assoc]
      apply ih.protect 1
      intro i v
      exact (g.step _ (by omega) i (by omega)).symm
  intro t
  apply Watched.Control.Seven.Edge.Sound.normal
  by_cases w : t<k
  · intro i
    rw [g.visible _ _ (by unfold site at *;omega)]
    exact r.lowerAt _ (by exact Nat.le_of_lt w) i
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt w)
  have f := Fork.westward (later j).1 (n+(limit h).station)
  rw [show b-41*↑(n+(limit h).station:Nat)=0 by unfold b site;omega] at f
  have u : k%13=(limit h).station%13 := by
    have g : ∀j : Fin 64,¬continueWith j.val →
        cost (limit j.val) (opening j.val)%13=(limit j.val).station%13 := by decide +kernel
    exact g ⟨h,l⟩ a
  exact f.phase (by omega)

end Tail
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint
