import Rule30.QuickStopBeatOutcome

/-! The receiver and the moving parser are compared on the
same physical runs. One control writes indefinitely. Both the
ordinary one and the terminal code are generated after startup. -/
namespace Rule30.Quick.Stop.Free.Port.Beat
open Rotor.Front.Pair.Compass.Queue
open Port.Queue (Safe Stable quiet Denied denied)
open Mode
open Ruler (frame)

set_option maxRecDepth 9000
set_option maxHeartbeats 14000000

theorem negative (s : Mode) (h : s≠active) : Stable (start s) := by
  cases s with
  | active => contradiction
  | zero => exact quiet (ready _) (east _ _) (n:=42) (i:=22) (by decide +kernel)
  | loop => exact quiet (ready _) (east _ _) (n:=40) (i:=0) (by decide +kernel)

theorem accepted :
    First (issued (start active)) 81 ∧ arrival (start active) 81=923 := by
  have y : clear (load active) 81=true ∧ choose (sample (Port.raw (load active) 81))=2 :=
    by decide +kernel
  have a := ready active
  refine ⟨a.positive (w:=27) (east _ _) (by decide) y.1 (by rw [y.2];decide),?_⟩
  rw [arrival,choice,delay,a.prefix (w:=27) (east _ _) (by decide) y.1 (Nat.le_refl _),y.2]

theorem interrupted : Denied (start active) 4 76 := by
  refine denied (n:=37) (k:=1) (r:=15) (ready _) (east _ _)
    (fun j h => accepted.1.2 j (by omega)) (by decide) (by decide) ?_
  decide +kernel

theorem pulses :
    Primed (run (start active) 22) ∧ delay (run (start active) 22)=0 ∧
    Primed (run (start active) 154) ∧ delay (run (start active) 154)=0 ∧
    Look.flag (start active) 880 ∧ operand (run (start active) 891)=125 ∧
    reports (start active) 923 := by
  have g := (ready active).break_at accepted.1
  have e : reports (start active) 923 := (g.2.1 _).mpr accepted.2.symm
  have m (k : Nat) (l : k<81) : delay (run (start active) (11*k))=0 := by
    have v := accepted.1.2 _ l
    simp only [issued,choice,decide_eq_false_iff_not] at v
    exact Classical.byContradiction v
  have z := (port false).2.2.1
  rw [ordinary,show date false-32=891 by decide] at z
  exact ⟨(ready _).visit (k:=2) (fun i h => accepted.1.2 i (by omega)),m 2 (by decide),
    (ready _).visit (k:=14) (fun i h => accepted.1.2 i (by omega)),m 14 (by decide),
    Look.late (ready _) e (by decide),z,e⟩

variable (s : Mode)

theorem exact (t : Nat) : reports (start s) t ↔ s=active ∧ t=923 := by
  by_cases h : s=active
  · subst s
    rw [((ready _).break_at accepted.1).2.1,accepted.2,iff_true_intro rfl,true_and]
  refine iff_of_false ?_ (fun v => h v.1)
  intro g
  have a := (ready s).armed
  have v := a.exact_stop.2.2.1.mp ⟨_,g⟩
  have y := negative s h
  exact a.exact_stop.1.mpr v ⟨0,fun i _ => by rw [y,y,period]⟩

theorem forecast (t : Nat) : Look.flag (start s) t ↔ s=active ∧ t=880 := by
  rw [Look.alarm (ready s),exact]
  exact ⟨fun g => ⟨g.2.1,by omega⟩,fun g => ⟨by omega,g.1,by omega⟩⟩

def signal (s : Mode) :=
  ∃ i,Flare.Focus.Path.live (program s) (tape s) i ∧ ∃ v,
    Binary.parse (clock s) 4 (frame (start s) (tick s i)) i v=true ∧ reserved v

theorem signal_iff : signal s ↔ s=active := by
  constructor
  · rintro ⟨i,g,v,e,h⟩
    have z := (((parse s g).2.2 _ _).mp e).2
    exact (detected s).mp ⟨i,by rw [←z];exact h⟩
  rintro rfl
  have g : Flare.Focus.Path.live (program active) (tape active) 2 := by
    intro j h
    rcases (by omega : j=0 ∨ j=1) with rfl|rfl <;> exact fun e => List.cons_ne_nil _ _ e
  exact ⟨2,g,_,((parse _ g).2.2 _ _).mpr ⟨rfl,rfl⟩,[],[],rfl⟩

theorem link :
    (signal s ↔ ∃ t,Look.flag (start s) t) ∧
    (signal s ↔ ∃ t,reports (start s) t) ∧
    (signal s ↔ ¬recovers (start s)) := by
  rw [signal_iff]
  refine ⟨⟨fun h => ⟨_,(forecast s _).mpr ⟨h,rfl⟩⟩,?_⟩,
    ⟨fun h => ⟨_,(exact s _).mpr ⟨h,rfl⟩⟩,?_⟩,?_,?_⟩
  · rintro ⟨t,g⟩
    exact ((forecast s t).mp g).1
  · rintro ⟨t,g⟩
    exact ((exact s t).mp g).1
  · rintro rfl
    exact (ready _).exact.1.mpr ⟨81,accepted.1.1⟩
  intro g
  apply Classical.byContradiction
  intro h
  have v := negative s h
  exact g ⟨0,fun t _ => by rw [v,v,period]⟩

theorem writes (n : Nat) :
    ∃ i,n<i ∧ n<tick loop i ∧ ∃ w,
      Parsed loop i (tick loop i) (true::w) ∧
      Moves loop (tick loop i) (tick loop (i+1)) ∧
      ((current loop (i+1)).tape=w++[true] ∨
       (current loop (i+1)).tape=w++[true,false,true]) ∧
      ¬reserved (current loop (i+1)).tape ∧
      run (start loop) (tick loop i) 3=idle (tick loop i) := by
  have y (j : Nat) : Flare.Focus.Path.live (program loop) (tape loop) j :=
    fun i _ => (forever i).1
  have l (i : Nat) : i≤tick loop i := by
    induction i with
    | zero => omega
    | succ i ih => exact Nat.lt_of_le_of_lt ih (commands loop (y (i+1))).1
  obtain ⟨i,a,w,v,h⟩ := more (n+1)
  have g := parse loop (y i)
  rw [v] at g
  exact ⟨i,a,Nat.lt_of_lt_of_le a (l _),w,g,commands _ (y (i+1)),h,
    (forever _).2,negative loop (by decide) _⟩

end Rule30.Quick.Stop.Free.Port.Beat
