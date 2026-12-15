import Rule30.QuickStopQueueOutcome
import Rule30.CompassQueueFlareRunwayUnique

/-! Compare the actual Queue moves and the stationary clock
on the same orbit. The command clock is external. It supplies
no information to the five-site alarm. -/
namespace Rule30.Quick.Stop.Free.Port.Queue
open Rotor.Front.Pair.Compass.Queue
open Flare.Retry.Anchor.Runway (Tape tape bits stop limit distinct walkUnique)
open Flare.Focus.Path (elapsed)
open Watched.Control.Motion.Vault.Ray (walk)
open CTS (next halted)

def current (s : Tape) := Flare.Focus.Path.state program (tape s)
def stamp (s : Tape) (i : Nat) := 2*elapsed program (tape s) i

variable (s : Tape)

theorem prior {i : Nat} (l : i<stop s) :
    ¬halted (current s i) ∧ ¬target.marked (current s i) := by
  have g : ∀ k : Fin 3,k.val<stop s →
      ¬halted (current s k.val) ∧ ¬target.marked (current s k.val) := by
    unfold halted Plan.Target.marked
    cases s with
    | empty => decide +kernel
    | single a => cases a <;> decide +kernel
    | pair a b => cases a <;> cases b <;> decide +kernel
  exact g ⟨i,Nat.lt_of_lt_of_le l (limit s)⟩ l

theorem boundary :
    (target.marked (current s (stop s)) ↔ hot s=true) ∧
    (halted (current s (stop s)) ↔ hot s=false) ∧
    (hot s=true → stamp s (stop s)<11*count s) := by
  unfold halted Plan.Target.marked
  cases s with
  | empty => decide +kernel
  | single a => cases a <;> decide +kernel
  | pair a b => cases a <;> cases b <;> decide +kernel

theorem liveTo {i : Nat} (l : i≤stop s) : Flare.Focus.Path.live program (tape s) i :=
  fun _ j => (prior s (Nat.lt_of_lt_of_le j l)).1

theorem earlier {i k : Nat} (h : i<k) (l : k≤stop s) : stamp s i<stamp s k :=
  Nat.mul_lt_mul_of_pos_left (Flare.Focus.Path.earlier (loaded s) rfl (liveTo s l) h) (by decide)

theorem commands {i : Nat} (h : i<stop s) :
    let q := clock s
    let u := elapsed program (tape s) i
    let v := elapsed program (tape s) (i+1)
    q.parse (q.row u) (3*i) (current s i).tape=true ∧
      (∀ t,q.RawMove [1,0,0] (q.row u) t ↔ t=v-u) ∧
      stamp s (i+1)=stamp s i+q.P*(v-u) ∧ 0<v-u := by
  obtain ⟨_,p,t,l,r,g,_⟩ := Flare.Focus.Path.move (loaded s) rfl (liveTo s h)
  dsimp only
  rw [←g,Nat.add_sub_cancel_left]
  refine ⟨p,r,?_,l⟩
  rw [stamp,stamp,←g,Nat.mul_add]
  rfl

theorem firstReport :
    (hot s=true ↔ (clock s).RawReport [1,0,0] 1 (stop s) 0) ∧
    (∀ i<stop s,¬(clock s).RawReport [1,0,0] 1 i 0) ∧
    (hot s=true ↔ ∃ i,(clock s).RawReport [1,0,0] 1 i 0) := by
  have a := (boundary s).1.symm.trans (raw s (stop s)).symm
  refine ⟨a,fun i l e => (prior s l).2 ((raw s i).mp e),?_,?_⟩
  · exact fun e => ⟨_,a.mp e⟩
  rintro ⟨i,h⟩
  apply Classical.byContradiction
  intro e
  have u := (boundary s).2.1.mpr (Bool.eq_false_iff.mpr e)
  have l : stop s≤i :=
    Nat.le_of_not_gt (fun g => (prior s g).2 ((raw s i).mp h))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [raw,Flare.Focus.Path.state,Flare.Focus.Path.plus] at h
  exact Rotor.Front.Pair.Compass.Queue.silent (p:=target) u k h


theorem correspondence :
    (¬recovers (start s) ↔ ∃ i,(clock s).RawReport [1,0,0] 1 i 0) ∧
    (alarm.eventually (start s) ↔ ∃ i,(clock s).RawReport [1,0,0] 1 i 0) :=
  ⟨(live s).trans (firstReport s).2.2,(eventual s).trans (firstReport s).2.2⟩

theorem right (s : Tape) : Flare.Prefix.End (start s) 90 := by
  constructor
  · have v : start s 90=(bits s).testBit 36 := upper s 36
    rw [v]
    cases s with
    | empty => decide
    | single a => cases a <;> decide
    | pair a b => cases a <;> cases b <;> decide
  intro i hi
  rw [show i=54+↑(i-54).toNat by omega,upper s (i-54).toNat]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Flare.Retry.Anchor.Runway.size s)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem unique {s r : Tape} {t u : Nat}
    (h : run (start s) t=run (start r) u) : s=r ∧ t=u := by
  have f := Flare.Retry.Edge.later (right s) t
  rw [h] at f
  have e := f.unique (Flare.Retry.Edge.later (right r) u)
  have q : t=u := by omega
  subst u
  have w : walk (bits s) t=walk (bits r) t := by
    apply Nat.eq_of_testBit_eq
    intro i
    have l := (upper s).run t i
    rw [Ruler.frame,h] at l
    exact l.symm.trans ((upper r).run t i)
  exact ⟨distinct (walkUnique w),rfl⟩

end Rule30.Quick.Stop.Free.Port.Queue
