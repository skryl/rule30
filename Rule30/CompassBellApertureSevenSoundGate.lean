import Rule30.WatchHeadCanalGapSeal
import Rule30.WatchHeadCanalEdit

/-!
Clip any Canal run at a deadline. The clock remains the original
thirteen-tick stream until the deadline. The shutdown works against
the entire eastern half-line, including late packets still in flight.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower)
open Canal.Gap (West shut)

def rail (a : Nat) : Nat → List Bool
  | 0 => shut
  | d+1 => Canal.clock a :: rail (a+1) d

def gate (d : Nat) (s : Row) : Row :=
  fun i => if i≤0 then Canal.Gap.control (rail 0 d) (-i).toNat else s i

theorem length (a d : Nat) : (rail a d).length=d+37 := by
  induction d generalizing a with
  | zero => exact Canal.Gap.length
  | succ d ih => rw [rail,List.length_cons,ih]

def Eastern (s u : Row) := ∀ i : Int,0<i → s i=u i

structure Ahead (s u : Row) (a d : Nat) : Prop where
  base : Lower s 0 a
  program : West u (rail a d)
  east : Eastern s u

variable {a d t : Nat} {s u : Row}

theorem gated (h : Lower s 0 0) (d : Nat) : Ahead s (gate d s) 0 d := by
  refine ⟨h,fun i => ?_,fun i l => ?_⟩
  · simp [gate]
  simp [gate,show ¬i≤0 by omega]

theorem Ahead.now (h : Ahead s u a (d+1)) : s 0=u 0 := by
  rw [h.base.current]
  have p := h.program
  rw [rail] at p
  exact p.head.symm

theorem Ahead.test (h : Ahead s u a (d+1)) : alarm.fires s ↔ alarm.fires u := by
  rw [alarm_iff,alarm_iff,h.now,h.east _ (by decide)]

theorem Ahead.next (h : Ahead s u a (d+1)) (z : ¬alarm.fires s) :
    Ahead (step s) (step u) (a+1) d := by
  have p := h.program
  rw [rail] at p
  refine ⟨h.base.next (mt (Canal.atZero _).mpr z),
    p.step (fun g => z (h.test.mpr ((Canal.atZero _).mpr g))),?_⟩
  intro i l
  have e : s (i-1)=u (i-1) := by
    by_cases b : i=1
    · subst i;exact h.now
    exact h.east _ (by omega)
  rw [step,step,e,h.east _ l,h.east _ (by omega)]

theorem Ahead.walk (h : Ahead s u a d) (l : t≤d) (q : ∀ i<t,¬alarm.fires (run s i)) :
    Ahead (run s t) (run u t) (a+t) (d-t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have p := ih (by omega) (fun i r => q i (by omega))
    rw [show d-t=d-(t+1)+1 by omega] at p
    exact p.next (q _ (by omega))

theorem Ahead.first (h : Ahead s u a d) (f : First s t) (e : t<d) : First u t := by
  have z : ∀ i≤t,alarm.fires (run s i) ↔ alarm.fires (run u i) := by
    intro i l
    have p := h.walk (t:=i) (by omega) (fun j b => f.2 j (by omega))
    rw [show d-i=d-(i+1)+1 by omega] at p
    exact p.test
  exact ⟨(z _ (by omega)).mp f.1,fun i l => mt (z i (by omega)).mpr (f.2 i l)⟩

theorem Ahead.closed (h : Ahead s u a d) (q : ∀ i<d,¬alarm.fires (run s i)) :
    ¬alarm.eventually u := by
  rintro ⟨t,p⟩
  by_cases v : t<d
  · have a := h.walk (t:=t) (by omega) (fun i l => q i (by omega))
    rw [show d-t=d-(t+1)+1 by omega] at a
    exact q t v (a.test.mpr p)
  have a := (h.walk (Nat.le_refl d) q).program
  rw [Nat.sub_self,rail] at a
  exact Canal.Gap.permanent a ⟨t-d,by rw [←run_add,Nat.add_sub_of_le (by omega : d≤t)];exact p⟩

end Rule30.Watched.Control.Seven.Edge.Sound
