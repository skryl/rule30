import Rule30.CompassBellCrestTempoFieldCarryTrill

/-! A strip of each ten-tick pulse is independent of the cells on its right.
This includes every sample of the three following command pairs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Rule30.HiddenTile
open Two.Feedback.Five
open Fir (view)
open Ruler (frame)


def line (s : Bool) : Choral.Line :=
  if s then ⟨66,0x23538d9e2cba19bc2,false⟩ else ⟨73,0x1573538d9e2cba19bc2,false⟩

def bitAt (s : Bool) (t i : Nat) :=
  (Choral.sweep (line s) (t%10)).bits.testBit (64-t%10-t/10-i)

def block (x : Row) (k t : Nat) := view (run x (43+30*k+t)) (-22+3*↑k)
def sample (x : Row) (k t i : Nat) := block x k t (-↑i)

variable {x : Row} {s : Bool} {t i : Nat}

set_option maxHeartbeats 1000000 in
theorem mask (s : Bool) : ∀i : Fin 73,i.val<(line s).size →
    head s (-64+↑i.val)=(line s).bits.testBit i.val := by
  cases s <;> decide +kernel

theorem band (h : Shape x s) : Choral.Has x (-64) (line s) := by
  have b : (line s).size=if s then 66 else 73 := by cases s <;> rfl
  constructor
  · intro i l
    rw [h _ (by cases s <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> omega)]
    exact mask s ⟨i,by cases s <;> simp [line] at l <;> omega⟩ l
  cases s <;> simp [line]

theorem enough (s : Bool) : ∀t : Fin 10,64-t.val<(Choral.sweep (line s) t.val).size := by
  cases s <;> decide +kernel

theorem sweep (h : Shape x s) (l : t<10) :
    Choral.Has (run x t) (-64+↑t) (Choral.sweep (line s) t) := by
  induction t with
  | zero => simpa using band h
  | succ t ih =>
    have b : 64-t<(Choral.sweep (line s) t).size := enough s ⟨t,by omega⟩
    rw [show (-64:Int)+↑(t+1:Nat)= -64+↑t+1 by omega,run,Choral.sweep]
    exact (ih (by omega)).next (by omega)

theorem read (h : Oak.Last x s) (k : Nat) (l : t<30) (q : i≤30) :
    sample x k t i=bitAt s t i := by
  let j := 3*k+t/10
  let d := t%10
  have b : 64-d<(Choral.sweep (line s) d).size := enough s ⟨d,by unfold d;omega⟩
  have a : d<10 := by unfold d;omega
  have h := (sweep (steady h j) a).1 (64-d-t/10-i) (by omega)
  rw [face,Fir.view_run,view,←run_add,show 43+10*j+d=43+30*k+t by unfold j d;omega,
    show (-22:Int)+↑j+(-64+↑d+↑(64-d-t/10-i:Nat))= -22+3*↑k+ -↑i by unfold j;omega] at h
  exact h

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Trill
