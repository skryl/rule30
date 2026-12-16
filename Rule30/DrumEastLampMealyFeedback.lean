import Rule30.DrumEastLampMealyFinite

/-! Change only the second write port in a separate comparison orbit.
The same input display now exposes the replacement as an operand.
Every later input display and result pair follows the same prescribed
transition tables with this one state change. -/
namespace Rule30.DrumEast.Lamp.Branch.Mealy
open Recurrent (frame frame_add translate)
open DrumMirror.Rail (Held)
open Roll (atSame)
open Stream.Reader (view seen)
open EdgeTrain (put)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 6000000

theorem shiftedPlan (fs : Tables) (s : Nat → Bool) (j : Nat) :
    tailProgram (plan fs s) (11*j)=plan (remaining fs j) (remaining s j) := by
  funext i
  simp only [tailProgram,plan,remaining]
  rw [show (11*j+i)/11=j+i/11 by omega,show (11*j+i)%11=i%11 by omega]

theorem calibratedTail (p : Program) (a b : Bool) (j k : Nat) :
    state (tailProgram (calibrated p) j) a b k=state (tailProgram p j) a b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [state,state,ih,tailProgram,tailProgram]
    exact (tuning _ _ _).2.2 _

theorem continuation (fs : Tables) (s : Nat → Bool) (a b : Bool) (j k : Nat) :
    state (tailProgram (program fs s) (11*j)) a b (11*k)=
      runState (remaining fs j) (remaining s j) a b k := by
  rw [program,calibratedTail,shiftedPlan,← trajectory,program,calibratedState]

def atInput (y : Row) (k : Nat) : Row :=
  fun i => run (frame y (660*(11*k)+330)) 32 (i-14)

theorem continueInput {p : Program} {j : Nat} {x : Row} {a b : Bool}
    (h : ∀n,Held x (tape p j n) 690 (wide a b)) (k : Nat)
    (e : visible p (j+11*k)) :
    let z := atInput x k
    let i := j+11*k
    stamp z=true ∧ z 46=xor (p i).2 (Stream.sign (prior p i)) ∧
      (z 86,z 76)=state (tailProgram p j) a b (11*k) := by
  obtain ⟨l,u,w⟩ := e
  have t := continueAt h (11*k) 1
  dsimp only at t
  rw [tape,issued,script,if_neg (by omega),suffix,if_pos u,w,List.append_assoc] at t
  have r := (Stream.arrived t).2.2
  have mark := Stream.Reader.stamp (m:=.front) (f:=false) r
  have g := r.data.after (m:=41) 32 (by decide)
  obtain ⟨d,_,y,v⟩ := Stream.Reader.taps (state (tailProgram p j) a b (11*k)).1
    (state (tailProgram p j) a b (11*k)).2
    (xor (p (j+11*k)).2 (Stream.sign (prior p (j+11*k))))
  rw [← frame_add] at mark g
  dsimp only
  refine ⟨(seen ..).mpr ?_,?_,?_⟩
  · intro i hi
    rw [mark i hi,atInput]
    exact atSame rfl (by omega)
  · exact (g 0 (by decide)).symm.trans d
  apply Prod.ext
  · dsimp only [atInput]
    exact (g 40 (by decide)).symm.trans v
  dsimp only [atInput]
  exact (g 30 (by decide)).symm.trans y

theorem elapsedInput (x : Row) (j k : Nat) (v : Bool) :
    atInput (Short.restart x j v) k=
      fun i => run (Short.changed x j v) (5375+94380*k) (Stream.Reader.path (tick (j+1+k))+i) := by
  have e : put (view x (Short.writeTick j)) 517 v=
      DrumMirror.Rail.shift (Short.changed x j v) (-Stream.Reader.path (Short.writeTick j)) := by
    funext i
    rw [put,DrumMirror.Rail.shift,Short.changed,put]
    split <;> split
    · rfl
    · omega
    · omega
    rw [view]
    exact atSame rfl (by omega)
  funext i
  rw [atInput,Short.restart,e,← frame_add]
  unfold frame
  rw [translate,← run_add,DrumMirror.Rail.shifted]
  unfold Stream.Reader.path Short.writeTick tick
  exact atSame (by omega) (by omega)

variable (fs : Tables) (s : Nat → Bool) (a b : Bool) (tail : Row) (j : Nat)

theorem injected (v : Bool) (n : Nat) :
    let p := program fs s
    let q := runState fs s a b (j+1)
    Held (Short.restart (row p a b tail) j v) (tape p (11*(j+1)) n) 690 (wide q.1 v) := by
  let p := program fs s
  have h := ready p a b tail (11*j+10) n
  have m : (p (11*j+10)).1=6 := (boundary ..).mpr (by omega)
  rw [issued,script,m,if_pos (by decide)] at h
  have r := Gate.overwrite (g:=6) h false v
  have e : frame (origin p a b tail (11*j+10)) 579=view (row p a b tail) (Short.writeTick j) := by
    funext i
    rw [origin,← frame_add,frame,view,row,DrumMirror.Rail.shifted,Stream.Reader.path,Short.writeTick]
    exact atSame (by omega) (by omega)
  have y : (state p a b (11*j+10)).2=(runState fs s a b (j+1)).1 := by
    rw [← trajectory,show 11*(j+1)=11*j+10+1 by omega,state]
    rfl
  rw [Lamp.replace,Lamp.physical,e,y,show 11*j+10+1=11*(j+1) by omega] at r
  exact r

theorem futureInput (v : Bool) (k : Nat) :
    let x := row (program fs s) a b tail
    let y := Short.changed x j v
    let z : Row := fun i => run y (5375+94380*k) (Stream.Reader.path (tick (j+1+k))+i)
    let q := runState fs s a b (j+1)
    stamp z=true ∧ z 46=s (j+1+k) ∧ (z 86,z 76)=
      runState (remaining fs (j+1)) (remaining s (j+1)) q.1 v k := by
  have h := continueInput (p:=program fs s) (j:=11*(j+1))
    (a:=(runState fs s a b (j+1)).1) (b:=v)
    (injected fs s a b tail j v) k ((displayAt ..).mpr (by omega))
  have g := displayed (j+1+k) (s (j+1+k)) (display fs s (j+1+k))
  rw [← program] at g
  dsimp only at h
  rw [elapsedInput,continuation,show 11*(j+1)+11*k=11*(j+1+k) by omega,g] at h
  exact h

theorem future (v : Bool) (k : Nat) :
    let x := row (program fs s) a b tail
    let y := Short.changed x j v
    let z : Row := fun i => run y (91175+94380*k) (Stream.Reader.path (Short.tick (j+1+k))+i)
    let q := runState fs s a b (j+1)
    observes z=true ∧ (z 76,z 81)=
      runState (remaining fs (j+1)) (remaining s (j+1)) q.1 v (k+1) := by
  have h := Short.continueRead (p:=program fs s) (j:=11*(j+1))
    (a:=(runState fs s a b (j+1)).1) (b:=v)
    (injected fs s a b tail j v) k ((boundary ..).mpr (by omega))
  rw [Short.elapsed,continuation] at h
  exact h

end Rule30.DrumEast.Lamp.Branch.Mealy
