import Rule30.BobbinRelayRailTwinLiveBoot
import Rule30.BobbinRelayRailTwinPace

/-!
A single bare ray controls the forward speed. A complete 708-ray record placed
at tick zero survives the first 15 ordinary ticks whenever the incoming seam
trace is a full pulse. This holds at an arbitrary cut, with any continuation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Pace
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def seed (b : Bool) (s : Tape) := Rec.concat (head b).testBit 64 s
def frame (b : Bool) (s : Tape) := steps (seed b s) 15

theorem changed (b v : Bool) (s : Tape) : replace (seed b s) 37 v=seed v s := by
  have same (b v : Bool) (i : Fin 64) :
      i.val≠37 → (head b).testBit i.val=(head v).testBit i.val := by decide +revert +kernel
  funext i
  rw [replace,seed,seed,Rec.concat,Rec.concat]
  split
  · subst i
    cases v <;> rfl
  split
  · exact same b v ⟨i,by assumption⟩ (by assumption)
  rfl

theorem raw (b : Bool) (s : Tape) : seed b s 37=b := by cases b <;> rfl

theorem lit (b : Bool) : Live.fits 62 (head b) (pulse.reverse++marker b)=true := by
  cases b <;> decide +kernel

theorem prepared (b : Bool) (s : Tape) : Ready (frame b s) 64 pulse 0 (marker b) := by
  have p : Window (seed b s) 0 (62+2) (head b).testBit := by
    intro i hi
    rw [Nat.zero_add,seed,Rec.concat,if_pos hi]
  obtain ⟨h,f⟩ := Live.split (Live.fits_ok p (lit b))
  exact ⟨rfl,h,rfl,f⟩

theorem fixed : Repeat.manyBits pulse bits % 2^708=bits % 2^708 := by
  decide +kernel

theorem present {x : Tape} {n : Nat} (h : At (steps x 15) n pulse)
    (w : Window x n 708 record) : Window (steps x 15) n 708 record := by
  intro i hi
  have f := congrArg (fun m : Nat => m.testBit i) fixed
  change trace (steps x 15) n 15=pulse at h
  change drop (steps x 15) n i=_
  rw [Repeat.before,h,fillLocalMany (x:=drop x n) (y:=record) w _ i hi]
  simpa only [Repeat.many_ok,Nat.testBit_mod_two_pow,hi,decide_true,Bool.true_and,record] using f

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Pace
