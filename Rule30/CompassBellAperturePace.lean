import Rule30.CompassBellApertureSynchronize
import Rule30.CompassBellApertureSeparate

/-!
The size-only margin leaves room for at least two physical ticks
per tag command on every admitted input. The simulation relation
records both trajectories through the first mark. It imposes no
test or clock on the detector. It is not a state decoder.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits

theorem duration (m n : Nat) (a : m≠n) :
    ∃ j, FirstMark (round m n) j ∧ j≤12*(m+n) := by
  generalize e : m+n=t
  induction t using Nat.strongRecOn generalizing m n with
  | ind t ih =>
    by_cases b : m%2=n%2
    · have u : 2≤t := by omega
      obtain ⟨j,f,r⟩ := ih (m/2+n/2) (by omega) (m/2) (n/2) (by omega) rfl
      exact ⟨_,(same m n b).transfer f,by unfold span;omega⟩
    exact ⟨_,different m n b,by unfold span;omega⟩

theorem bound {h m n : Nat} {p q : Bool} (a : Reaches (source h m n p q)) :
    ∃ j, FirstMark (source h m n p q) j ∧ j+48≤5*turns h m n := by
  have z := (load h m n p q).continue.mp a
  obtain ⟨j,f,r⟩ := duration _ _ ((compare _ _).mp z)
  refine ⟨_,(load h m n p q).transfer f,?_⟩
  have t : value m p+value n q≤2*(m+n)+2 := by
    unfold value
    cases p <;> cases q <;> simp <;> omega
  have b := Nat.mul_le_mul_left (2^h) t
  rw [Nat.mul_add _ (value m p) (value n q)] at b
  unfold turns
  omega

namespace Physical

open Watched (alarm)

def board (h m n : Nat) (p q : Bool) := (station h).row (tape h m n p q)

theorem correct_board (h m n : Nat) (p q : Bool) :
    Reaches (source h m n p q) ↔ alarm.eventually (board h m n p q) :=
  encoded h (margin h) m n p q

theorem buffer (h m n : Nat) (p q : Bool) (t : Nat) (a : t<10*turns h m n) :
    ¬alarm.fires (run (board h m n p q) t) := by
  have e : 10*turns h m n≤60*margin h m n+60 := by unfold margin launch;omega
  have f := exact (margin h m n) m n p q
  rw [board,station,installed]
  dsimp only at f
  split at f
  · exact f.2 _ (by unfold depth;omega)
  split at f
  · exact f.2 _ (by unfold depth;omega)
  split at f
  · exact fun g => f ⟨_,g⟩
  exact f.2 _ (by unfold depth;omega)

theorem through {h m n i : Nat} {p q : Bool}
    (u : ∀ j<i, ¬Mark (At (source h m n p q) j)) (t : Nat) (a : t<2*i) :
    ¬alarm.fires (run (board h m n p q) t) := by
  intro b
  obtain ⟨j,f,r⟩ := bound ((correct_board h m n p q).mpr ⟨t,b⟩)
  have l : i≤j := Nat.le_of_not_gt (fun v => u j v f.1)
  exact buffer h m n p q t (by omega) b

theorem following (c : State) (i : Nat) : At c (i+1)=CTS.next (At c i) := by
  induction i generalizing c with
  | zero => rfl
  | succ j ih => exact ih _

def simulation : Simulation (@CTS.next Digits.program) Mark alarm where
  Rel c x := ∃ h m n p q i,
    c=At (source h m n p q) i ∧ x=run (board h m n p q) (2*i) ∧
      ∀ j<i, ¬Mark (At (source h m n p q) j)
  finish := by
    rintro _ _ ⟨h,m,n,p,q,i,rfl,rfl,u⟩ a
    obtain ⟨t,b⟩ := (correct_board h m n p q).mp ⟨i,a⟩
    have e : 2*i≤t := Nat.le_of_not_gt (fun z => through u t z b)
    exact ⟨t-2*i,by rw [←run_add,Nat.add_sub_of_le e];exact b⟩
  advance := by
    rintro _ _ ⟨h,m,n,p,q,i,rfl,rfl,u⟩ a
    have r : ∀ j<i+1, ¬Mark (At (source h m n p q) j) := by
      intro j k
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k) with b|rfl
      · exact u _ b
      exact a
    refine ⟨2,by decide,⟨h,m,n,p,q,i+1,(following _ _).symm,?_,r⟩,?_⟩
    · rw [←run_add,Nat.mul_succ]
    intro j k
    rw [←run_add]
    exact through r _ (by omega)

theorem initialized (h m n : Nat) (p q : Bool) :
    simulation.Rel (source h m n p q) (board h m n p q) :=
  ⟨h,m,n,p,q,0,rfl,rfl,by intro j a;omega⟩

theorem nonregular_alarm (h : Nat) :
    ¬Ring.Peak.Color.regular (fun w => alarm.eventually ((station h).row w)) :=
  nonregular h (fun m n => (correct_board h m n false false).symm)

end Physical
end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits
