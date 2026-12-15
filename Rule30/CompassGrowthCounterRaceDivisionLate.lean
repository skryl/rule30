import Rule30.CompassGrowthCounterRaceDivisionSim

/-!
Arbitrarily many conditional regenerations can precede a successful
alarm. Powers of thirteen visit the first hot digit at any desired
pass. Twice those powers take a permanently quiet route.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division
open Stop (detector)
open Queue.Flare (lit)

def FirstHot : Nat → Nat → Prop
  | y, 0 => hit (phase y)=true
  | y, k+1 => hit (phase y)=false ∧ FirstHot (y/13) k

def contact : Nat → Nat → Nat → Nat
  | m, y, 0 => m+y
  | m, y, k+1 => contact (restart m y) (y/13) k

theorem later (m y k : Nat) : m+39*k≤contact m y k := by
  induction k generalizing m y with
  | zero => rw [contact];omega
  | succ k ih =>
    rw [contact]
    have f := ih (restart m y) (y/13)
    have h : m+39≤restart m y := by unfold restart lastX refill;omega
    omega

theorem FirstHot.bad {y k : Nat} (g : FirstHot y k) : Bad y := by
  induction k generalizing y with
  | zero => exact (Division.bad y).mpr (.inl g)
  | succ k ih => exact (Division.bad y).mpr (.inr (ih g.2))

theorem Gate.prepend {p s m n t : Nat} {ns : List Nat} {z : Row}
    (a : Gate p s m n ns z) (h : Queue.Flare.first (run z (gap p s n)) t) :
    Queue.Flare.first z (gap p s n+t) := by
  apply Queue.Flare.first.shift h
  intro i l f
  exact a.safe (Nat.le_of_lt l) ((Stop.fires _).mpr f)

theorem first_hit {p s m y k : Nat} {z : Row} (a : Drain p s m y z) (g : FirstHot y k) :
    Queue.Flare.first z (visit p (contact m y k)-s+20) := by
  induction k generalizing s m y z with
  | zero =>
    rw [contact]
    have f := a.roomFor a.bound
    exact a.ready.hot (by omega) ((flag a.room.1 y).trans g)
  | succ k ih =>
    have y_pos : 0<y := by
      have h : y≠0 := by rintro rfl;exact zero_good g.bad
      omega
    have q := transfer a y_pos g.1
    have h := ih (divide q a.room.1) g.2
    have f := a.prepend (q.prepend h)
    have l := later (restart m y) (y/13) k
    have u := a.roomFor a.bound
    have v := q.roomFor q.bound
    rw [contact]
    have r : lastX m y+13=restart m y := rfl
    rw [show visit p (contact (restart m y) (y/13) k)-s+20=
        gap p s (m+y)+(gap p (finish p (m+y)) (lastX m y)+
          (visit p (contact (restart m y) (y/13) k)-finish p (lastX m y)+20)) by
      unfold gap finish visit at *;omega]
    exact f

theorem report (p : Nat) {y k : Nat} (g : FirstHot y k) :
    Queue.Flare.first ((code p plan).row (Growth.input p y)) (visit p (contact 2 y k)+20) := by
  rw [encoded _ _ _ _ (planned p y)]
  have f := first_hit (start p y) g
  rw [show visit p (contact 2 y k)+20=meet p+(visit p (contact 2 y k)-meet p+20) by
    unfold visit meet;omega]
  apply Queue.Flare.first.shift f
  intro i h e
  exact Cascade.safe _ (Nat.le_refl p) (Nat.le_refl p) (Nat.le_of_lt h) ((Stop.fires _).mpr e)

theorem powers (k : Nat) : FirstHot (13^k) k := by
  induction k with
  | zero => exact (by decide +kernel : hit (phase 1)=true)
  | succ k ih =>
    rw [FirstHot,Nat.pow_succ,Nat.mul_div_cancel _ (by decide)]
    have q : phase (13^k*13)=phase 0 := by apply Fin.ext;dsimp [phase];omega
    rw [q]
    exact ⟨by decide +kernel,ih⟩

theorem double (k : Nat) : ¬Bad (2*13^k) := by
  induction k with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one,bad,show 2/13=0 by decide]
    exact not_or.mpr ⟨by decide +kernel,zero_good⟩
  | succ k ih =>
    rw [bad,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_div_cancel _ (by decide)]
    have q : phase (2*13^k*13)=phase 0 := by apply Fin.ext;dsimp [phase];omega
    rw [q]
    exact not_or.mpr ⟨by decide +kernel,ih⟩

theorem unbounded (p k : Nat) :
    ∃ t≥visit p (2+39*k)+20,
      Queue.Flare.first ((code p plan).row (Growth.input p (13^k))) t ∧
      ¬detector.eventually ((code p plan).row (Growth.input p (2*13^k))) := by
  refine ⟨_,?_,report p (powers k),?_⟩
  · have f := later 2 (13^k) k
    unfold visit;omega
  rw [behavior]
  simp [double]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division
