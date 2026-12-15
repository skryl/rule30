import Rule30.CompassQueueFlareRunwayWitness

/-! Raw Queue commands up to the first mark or exhaustion.
The direct and generated cases use the same command rules. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
open CTS (next halted)
open Focus.Path (state elapsed live)

def stop : Tape → Nat
  | .empty => 0
  | .pair false false => 2
  | .pair true false => 3
  | _ => 1

def current (s : Tape) := state program (tape s)
def stamp (s : Tape) (i : Nat) := 2*elapsed program (tape s) i

variable (s : Tape)

theorem limit : stop s≤3 := by
  cases s with
  | empty => decide
  | single a => cases a <;> decide
  | pair a b => cases a <;> cases b <;> decide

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
    (target.marked (current s (stop s)) ↔ date s<28644) ∧
    (halted (current s (stop s)) ↔ date s=28644) ∧
    (date s<28644 → stamp s (stop s)<date s) ∧
    date s≤28644 := by
  unfold halted Plan.Target.marked
  cases s with
  | empty => decide +kernel
  | single a => cases a <;> decide +kernel
  | pair a b => cases a <;> cases b <;> decide +kernel

theorem liveTo {i : Nat} (l : i≤stop s) : live program (tape s) i :=
  fun _ j => (prior s (Nat.lt_of_lt_of_le j l)).1

theorem earlier {i k : Nat} (h : i<k) (l : k≤stop s) : stamp s i<stamp s k :=
  Nat.mul_lt_mul_of_pos_left (Focus.Path.earlier (loaded s) rfl (liveTo s l) h) (by decide)

theorem commands {i : Nat} (h : i<stop s) :
    let q := clock s
    let u := elapsed program (tape s) i
    let v := elapsed program (tape s) (i+1)
    q.parse (q.row u) (3*i) (current s i).tape=true ∧
      (∀ t,q.RawMove [1,0] (q.row u) t ↔ t=v-u) ∧
      stamp s (i+1)=stamp s i+q.P*(v-u) ∧ 0<v-u := by
  obtain ⟨_,p,t,l,r,g,_⟩ := Focus.Path.move (loaded s) rfl (liveTo s h)
  dsimp only
  rw [←g,Nat.add_sub_cancel_left]
  refine ⟨p,r,?_,l⟩
  rw [stamp,stamp,←g,Nat.mul_add]
  rfl

theorem firstReport :
    (date s<28644 ↔ (clock s).RawReport [1,0] 1 (stop s) 0) ∧
    (∀ i<stop s,¬(clock s).RawReport [1,0] 1 i 0) ∧
    (date s<28644 ↔ ∃ i,(clock s).RawReport [1,0] 1 i 0) := by
  have a := (boundary s).1.symm.trans (report s (stop s)).symm
  refine ⟨a,fun i l e => (prior s l).2 ((report s i).mp e),?_,?_⟩
  · exact fun e => ⟨_,a.mp e⟩
  rintro ⟨i,h⟩
  apply Classical.byContradiction
  intro e
  have z := (boundary s).2.2.2
  have u := (boundary s).2.1.mpr (by omega)
  have l : stop s≤i :=
    Nat.le_of_not_gt (fun g => (prior s g).2 ((report s i).mp h))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [report,state,Focus.Path.plus] at h
  exact Queue.silent (p:=target) u k h

theorem alarmRaw : alarm.eventually (start s) ↔
    ∃ i,(clock s).RawReport [1,0] 1 i 0 :=
  (eventual s).trans (firstReport s).2.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
