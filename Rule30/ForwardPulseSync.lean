import Rule30.ForwardPulseScout

/-!
The decision in each scout interval precedes a synchronization
bell at 64U from the origin. If the tape is nonempty, wait another
448U from this bell. Thus both timers can grow by eight with no
stored elapsed time. At the final bell a second pair can read the
entire program directly and begin its own search.
-/
namespace Rule30.ForwardPulse
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (panel code data limit)
open Pulse (Word)
open CTS (Program)
open ForwardDelay (beat positive setup)
open ForwardSlice (device)

def release (U : Nat) := 64*U

theorem rhythm (U : Nat) : release U+448*U=release (8*U) := by
  unfold release
  omega

/-- The opening date t and reporting scale V are specifications.
The second timer needs only the immediately preceding bell. -/
inductive Scheduled : Scout → Nat → Nat → Prop
  | arrived {s t} :
      s.reading.value=none → t+26*s.front<release s.front → Scheduled s t s.front
  | more {s t b V} :
      s.reading.value=some b → t+26*s.front<release s.front →
      release s.front<t+26*s.front+coast b s.front →
      Scheduled (s.advance b) (t+26*s.front+coast b s.front) V → Scheduled s t V

theorem timing (p : Program) (k : Nat) (w : Word) {e : Nat}
    (h : e≤beat p (3*k)) :
    Scheduled (sweep p k w) (e+opening 0 (beat p (3*k))) (beat p (limit (3*k) w)) := by
  induction w generalizing k e with
  | nil =>
    have u := positive p (3*k)
    rw [show limit (3*k) []=3*k by simp [limit]]
    exact .arrived (head p k 0 [])
      (by simp only [sweep,release,opening];omega)
  | cons b w ih =>
    have u := positive p (3*k)
    refine .more (b:=b) (head p k 0 (b::w)) ?_ ?_ ?_
    · simp only [sweep,release,opening];omega
    · cases b <;> simp [sweep,release,opening,coast] <;> omega
    have e' : e+pop b (beat p (3*k))≤beat p (3*(k+1)) := by
      rw [Nat.mul_succ,ForwardDelay.nextBeat]
      cases b <;> simp [pop] <;> omega
    have a := ih (k+1) e'
    rw [Nat.mul_succ,ForwardDelay.nextBeat] at a
    rw [moving,Queue.consLimit]
    change Scheduled _ (e+opening 0 (beat p (3*k))+26*beat p (3*k)+coast b (beat p (3*k))) _
    rw [Nat.add_assoc e,duration,Nat.add_assoc e,coastTime,←Nat.add_assoc]
    exact a

theorem synchronized (p : Program) (w : Word) :
    Scheduled (scout (panel p).P ((code p).row w)) (opening 0 (panel p).P)
      (beat p (limit 0 w)) := by
  have e : scout (panel p).P ((code p).row w)=sweep p 0 w := by
    have h : (panel p).source= -2 := rfl
    simp [scout,sweep,event,base,rail,h,beat,Queue.encoded]
  rw [e]
  have a := timing p 0 w (Nat.zero_le _)
  simpa [beat] using a

theorem retained (p : Program) (w : Word) (j : Nat) :
    ∀ i≥(0:Int), frame ((code p).row w) (release (beat p j)) i=((code p).row w) i := by
  intro i hi
  have a := (panel p).periodic (Queue.launch 0 w) 0 (64*2^j) i
    (Int.lt_of_lt_of_le (ForwardQueue.clearance p 0) hi)
  rw [Nat.pow_zero,Nat.one_mul] at a
  rw [ForwardQueue.encoded,release,beat,Nat.mul_left_comm]
  change (panel p).after ((panel p).stream _) (64*2^j) i=_
  rw [Queue.Panel.clock]
  exact a

theorem lateHeader (p : Program) (w : Word) (j : Nat) :
    setup p.size (data p).length (frame ((code p).row w) (release (beat p j)))=device p := by
  rw [←ForwardDelay.header p w]
  unfold setup ForwardSlice.load
  congr 1
  apply congrArg List.ofFn
  funext i
  unfold ForwardPace.prep ForwardPace.window ForwardPace.literal
  exact Ruler.same (retained p w j) _ _ (by omega)

end Rule30.ForwardPulse
