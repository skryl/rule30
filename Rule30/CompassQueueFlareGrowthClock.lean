import Rule30.CompassQueueFlareGrowthCode

/-! Every generation uses the same raw clock. The negative branch
continues to process unbounded tapes on that clock forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth
open Focus.Path (elapsed)
open CTS (next)
open Prefix (alarm)

def age (d : Nat) (b : Bool) := Focus.Path.elapsed program (input d b)
def stamp (d : Nat) (b : Bool) (i : Nat) := 1024*age d b i

theorem launched (d : Nat) (b : Bool) :
    (clock d b).E=launch 0 (input d b) := rfl

theorem activeUntil (d : Nat) (b : Bool) :
    Focus.Path.live program (input d b) (steps d) :=
  fun i l => ((route d b).2 i l).1

theorem available (d : Nat) (b : Bool) (i : Nat) (l : b=true → i≤steps d) :
    Focus.Path.live program (input d b) i := by
  cases b
  · exact fun j _ => (endless d j).1
  exact fun j v => activeUntil d true j (Nat.lt_of_lt_of_le v (l rfl))

theorem timing (d : Nat) (b : Bool) : stamp d b (steps d)=time d b := by
  rw [stamp,age,calibrated,trueTime]

theorem strict (d : Nat) (b : Bool) (i j : Nat)
    (l : b=true → j≤steps d) (e : i<j) : stamp d b i<stamp d b j :=
  Nat.mul_lt_mul_of_pos_left
    (Focus.Path.earlier (moving d b).1 (launched d b) (available d b j l) e) (by decide)

theorem running (d : Nat) (b : Bool) (i : Nat) (a : Int) :
    (clock d b).row (age d b i) a=run (code.row (input d b)) (stamp d b i) (a+↑(stamp d b i)) := by
  rw [installed]
  rfl

theorem command (d : Nat) (b : Bool) (i : Nat) (l : b=true → i<steps d) :
    let c := clock d b
    let n := age d b i
    let s := atStep (input d b) i
    c.State s n ∧ c.parse (c.row n) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ v,c.RawMove [6,4,0,0] (c.row n) v ↔ v=t) ∧
        n+t=age d b (i+1) ∧ c.State (next s) (n+t) :=
  Focus.Path.move (moving d b).1 (launched d b)
    (available d b (i+1) (fun e => l e))

theorem writing (d r : Nat) :
    let c := clock d false
    let i := writeAt d r
    let n := age d false i
    let s := atStep (input d false) i
    s.tape.length=2*(3*2^d+r) ∧ Writes s ∧ c.State s n ∧
    c.parse (c.row n) (3*i) s.tape=true ∧ ¬c.Mark 4 3 (c.row n) ∧
    ∃ t,0<t ∧ c.RawMove [6,4,0,0] (c.row n) t ∧ c.State (next s) (n+t) := by
  obtain ⟨a,h,t,l,v,_,s⟩ := command d false (writeAt d r) (by simp)
  exact ⟨(growing d r).1,(growing d r).2,a,h,
    fun e => (endless d _).2 (((clock d false).mark (p:=target) a).mpr e),
    t,l,(v t).mpr rfl,s⟩

theorem guard (d : Nat) (b : Bool) (t : Nat) (l : t<time d b) :
    ¬alarm.fires (run (code.row (input d b)) t) ∧
      ¬Key.event (run (code.row (input d b)) t) := by
  rw [installed,Prefix.fires]
  exact Focus.Path.guard program (input d b) (steps d) (wait (input d b)) t l

theorem observed (d : Nat) (b : Bool) :
    let c := clock d b
    let x := code.row (input d b)
    let s := atStep (input d b) (steps d)
    let n := age d b (steps d)
    c.State s n ∧ c.parse (c.row n) (3*steps d) s.tape=true ∧
    (rings x ↔ c.Mark 4 3 (c.row n)) ∧
    (rings x ↔ b=true) ∧
    (b=true → first x (315+209*time d b)) ∧
    (rings (Copy.flip (run x (time d b)) (place d b)) ↔ ¬rings x) := by
  obtain ⟨a,h,r,v,g⟩ := Focus.Path.result (activeUntil d b) (calibrated d b)
  have bit : (atStep (input d b) (steps d)).tape.head?=some true ↔ b=true := by
    rw [(route d b).1]
    cases b
    · exact ⟨fun h => (by cases h),fun h => (by cases h)⟩
    exact iff_of_true rfl rfl
  dsimp only
  rw [installed,age,calibrated]
  refine ⟨a,h,?_,r.trans bit,fun e => v (bit.mpr e),g⟩
  exact (r.trans bit).trans ((promoted d b).symm.trans
    ((clock d b).mark (p:=target) a))

theorem earliest (d : Nat) : first (code.row (input d true)) (315+209*time d true) :=
  (observed d true).2.2.2.2.1 rfl

theorem quiet (d : Nat) : ¬rings (code.row (input d false)) :=
  fun e => Bool.noConfusion ((observed d false).2.2.2.1.mp e)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth
