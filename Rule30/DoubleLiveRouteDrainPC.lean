import Rule30.DoubleLiveRouteDrainCore

/-!
Six instruction labels. The current instruction is a function of
five actual sites, even at a return from a conditional decrement.
One further sample reads the operand of that instruction.
-/
namespace Rule30.Two.Drain
open Double.Live

inductive PC where
  | loop
  | test
  | gate
  | extra
  | sink
  | stop
  deriving DecidableEq, Repr

def program : PC → Instr PC
  | .loop => .decY .test .gate
  | .test => .decX .extra .loop
  | .gate => .decX .stop .sink
  | .extra => .decY .loop .sink
  | .sink => .decX .sink .sink
  | .stop => .halt

/-- Read the PC without any external instruction count or phase. -/
def control (z : Row) : PC :=
  if z 0 then
    if z (-1) then (if z (-65) then .test else .gate)
    else if z (-59) then (if z 1 then .loop else .extra) else .sink
  else .stop

def more (pc : PC) (z : Row) : Bool :=
  match pc with
  | .loop | .extra => yMore z
  | .test | .gate => z 1
  | .sink => z (-121)
  | .stop => false

def follow (pc : PC) (v : Bool) : PC × Nat :=
  match pc with
  | .loop => (if v then .test else .gate,122)
  | .test => (if v then .extra else .loop,6)
  | .gate => if v then (.stop,1) else (.sink,6)
  | .extra => (if v then .loop else .sink,128)
  | .sink => (.sink,256)
  | .stop => (.stop,0)

def cue (z : Row) := follow (control z) (more (control z) z)

def Empty (i : Nat) (z : Row) := Fits z (xs i) (fun _ => false)

inductive Rel : Config PC → Row → Prop
  | loop {i j z} (h : Ready i j z) : Rel ⟨.loop,i,j⟩ z
  | test {i j z} (h : Ready i (j+1) z) : Rel ⟨.test,i,j⟩ (run z 122)
  | gate {i z} (h : Ready i 0 z) : Rel ⟨.gate,i,0⟩ (run z 122)
  | extra {i j z} (h : Ready (i+1) (j+1) z) : Rel ⟨.extra,i,j⟩ (run z 128)
  | sink {i z} (h : Empty i z) : Rel ⟨.sink,i,0⟩ z
  | stop {i z} (h : Ready (i+1) 0 z) : Rel ⟨.stop,i,0⟩ (run z 123)

variable {s : Config PC} {z : Row} {i j : Nat}

theorem label (h : Rel s z) : control z=s.pc := by
  cases h with
  | loop h =>
    obtain ⟨a,b,c⟩ := head h.1
    simp [control,a,b,c,h.2,ys,unary]
  | test h =>
    obtain ⟨a,b⟩ := active h.1 (by simp [ys,unary])
    simp [control,a,b,h.later]
  | gate h =>
    obtain ⟨a,b⟩ := active h.1 (by simp [ys,unary])
    simp [control,a,b,h.later]
  | extra h =>
    obtain ⟨a,b,c⟩ := head h.middle
    simp [control,a,b,c,h.selected,ys,unary]
  | sink h =>
    obtain ⟨a,b,c⟩ := head h
    simp [control,a,b,c]
  | @stop i z h =>
    have f : run z 123 0=false := (Fits.heads h.1 1).2.2.1
    simp [control,f]

theorem live (h : Rel s z) :
    match program s.pc with
    | .decX _ _ => more s.pc z=decide (0<s.x)
    | .decY _ _ => more s.pc z=decide (0<s.y)
    | _ => True := by
  cases h with
  | loop h => exact h.yMore
  | test h => exact h.xMore
  | gate h => exact h.xMore
  | extra h => exact h.extra
  | @sink i z h =>
    change z (-121)=decide (0<i)
    rw [(Route.raw h).2.2.1]
    simp [xs]
  | stop => trivial

theorem Empty.quiet (h : Empty i z) (t : Nat) :
    ¬(detector false).fires (run z t) := by rw [Fits.event h];simp

theorem signal (h : Rel s z) : (detector false).fires z ↔ stopped program s := by
  cases h with
  | loop h => exact iff_of_false (h.quiet 0 (by omega)) (by intro k;contradiction)
  | test h => exact iff_of_false (h.quiet 122 (by omega)) (by intro k;contradiction)
  | gate h => exact iff_of_false (h.quiet 122 (by omega)) (by intro k;contradiction)
  | extra h => exact iff_of_false (h.quiet 128 (by omega)) (by intro k;contradiction)
  | sink h => exact iff_of_false (h.quiet 0) (by intro k;contradiction)
  | stop h => exact iff_of_true ((h.fires 123).mpr ⟨rfl,rfl,by omega⟩) rfl

/-- A single intervention at the X test changes the *physical* PC
six ticks later. Both trajectories are genuine unmodified orbits of
the same program on alternative values of the current X register. -/
theorem choose (h : Ready i (j+1) z) (l : i≤1) (v : Bool) :
    let u := Route.write (run z 122) v
    Rel ⟨.test,v.toNat,j⟩ u ∧
    control (run u 6)=(if v then .extra else .loop) ∧
    Rel ⟨if v then .extra else .loop,0,j⟩ (run u 6) := by
  obtain ⟨w,f,_,e⟩ := change h l v
  dsimp only
  rw [e,← run_add]
  refine ⟨.test f,?_⟩
  cases v
  · exact ⟨label (.loop (single f)),.loop (single f)⟩
  exact ⟨label (.extra f),.extra f⟩

end Rule30.Two.Drain
