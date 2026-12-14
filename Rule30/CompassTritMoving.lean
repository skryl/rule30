import Rule30.CompassTritFixed

/-!
The obstruction also covers one fixed observation of the moving
row at every tick with the same board. A single command contains
a finite interval of such observations. An absolute site, which
moves across these coordinates, is outside this statement.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Sweep (label)
open Ruler (frame)

def watch (p : Row → Bool) (x : Row) : Nat → Bool
  | 0 => p x
  | t+1 => watch p x t || p (frame x (t+1))

theorem watches (p : Row → Bool) (x : Row) (t : Nat) :
    watch p x t=true ↔ ∃ s, s≤t ∧ p (frame x s)=true := by
  induction t with
  | zero => simp [watch,Ruler.origin]
  | succ t ih =>
    rw [watch,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,h,u⟩|v)
      · exact ⟨i,by omega,u⟩
      exact ⟨_,Nat.le_refl _,v⟩
    rintro ⟨i,h,u⟩
    by_cases a : i=t+1
    · exact .inr (by rw [←a];exact u)
    exact .inl ⟨i,by omega,u⟩

namespace Panel
variable (q : Panel)

def gate (p : Row → Bool) (n : Nat) := watch p (q.row n) (q.time n)

theorem observes (p : Row → Bool) (n : Nat) :
    hits (q.gate p) n ↔ ∃ t, p (frame (q.row n) t)=true := by
  constructor
  · rintro ⟨i,e⟩
    obtain ⟨s,_,u⟩ := (watches ..).mp e
    exact ⟨q.elapsed n i+s,by rw [Ruler.add,(q.reaches n i).2.2,u]⟩
  rintro ⟨t,e⟩
  induction t using Nat.strongRecOn generalizing n with
  | ind t ih =>
    by_cases a : t≤q.time n
    · exact ⟨0,(watches ..).mpr ⟨t,a,e⟩⟩
    have u := q.bound (rfl : Gray.index n=_)
    have z := (q.fastBound (Gray.index n)).1
    have g : p (frame (q.row (step n)) (t-q.time n))=true := by
      unfold step
      rw [←q.done,←Ruler.add,Nat.add_sub_of_le (by omega),e]
    obtain ⟨i,f⟩ := ih (t-q.time n) (by omega) _ g
    exact ⟨i+1,f⟩

theorem moving (p : Row → Bool) :
    ∃ cut : Option Nat, ∀ n, checker (q.gate p) cut n=true ↔
      ∃ t, p (frame (q.row n) t)=true := by
  obtain ⟨c,h⟩ := fixedPredicate (q.gate p)
  exact ⟨c,fun n => (h n).trans (q.observes p n)⟩

end Panel
end Rule30.Rotor.Front.Pair.Compass.Trit
