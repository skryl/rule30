import Rule30.TwoReachRaceOrder

/-!
Timing coincidence on two autonomous sources. Four conditional
cycles in one stage act by their commutator exactly when the two
first-halt events coincide. A lone event leaves the packet intact.
-/
namespace Rule30.Two.Reach.Race
open Feedback.Five (State packet)
open Barrington (Cycle)

def equality : Plan := [.left .ci,.right .bi,.left .c,.right .b]

theorem commutes (u v : Bool) (s : State) :
    apply equality u v s=Cycle.a.effect (u && v) s :=
  Cycle.commutator .a u v s

variable {d e : Shape} (x : Job d) (y : Job e)

def tieAt (h : Nat) := x.hit h && y.hit h

def tied (h : Nat) := (List.range (h+1)).any (tieAt x y)

def Coincide (h : Nat) := ∃ i, i≤h ∧ x.FirstAt i ∧ y.FirstAt i

theorem tie_iff (h : Nat) : tied x y h=true ↔ Coincide x y h := by
  simp only [tied,tieAt,Coincide,List.any_eq_true,List.mem_range,Nat.lt_succ_iff,
    Bool.and_eq_true,Job.fire]

theorem tie_step (h : Nat) :
    tied x y (h+1)=(tied x y h || (x.hit (h+1) && y.hit (h+1))) := by
  rw [tied,List.range_succ,List.any_append,tied]
  simp [tieAt]

theorem once (h : Nat) (u : x.hit (h+1)=true) : tied x y h=false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨i,l,v,_⟩ := (tie_iff x y h).mp e
  have := x.once u ((x.fire i).mpr v)
  omega

theorem same_time (s : State) (h : Nat) :
    trace x y equality s h=Cycle.a.effect (tied x y h) s := by
  induction h with
  | zero =>
    rw [trace,commutes]
    simp [tied,tieAt,show List.range 1=[0] by rfl]
  | succ h ih =>
    rw [trace,ih,tie_step,commutes]
    by_cases v : x.hit (h+1)=true
    · rw [once x y h v,Bool.false_or]
      rfl
    rw [Bool.eq_false_iff.mpr v,Bool.false_and,Bool.or_false]
    rfl

def tieBit (h : Nat) :=
  run (row x y equality 4) (tick d e equality h) (origin d e equality h+5)

theorem exact (h : Nat) : tieBit x y h=false ↔ Coincide x y h := by
  have a := physical x y equality 4 h 5 (by decide)
  rw [same_time] at a
  unfold tieBit
  rw [← tie_iff,show (5:Int)=↑(5:Nat) by rfl,a]
  cases tied x y h <;> decide

theorem unbounded :
    (∃ h, tieBit x y h=false) ↔ ∃ i, x.FirstAt i ∧ y.FirstAt i := by
  constructor
  · rintro ⟨h,g⟩
    obtain ⟨i,_,v⟩ := (exact _ _ _).mp g
    exact ⟨_,v⟩
  rintro ⟨i,g⟩
  exact ⟨i,(exact _ _ _).mpr ⟨_,Nat.le_refl _,g⟩⟩

end Rule30.Two.Reach.Race
