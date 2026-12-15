import Rule30.CompassBellApertureSevenSoundPortSpoolLoad

/-! The reader advances from its own two coordinates and the cells
at offsets −2, −1, 6 and 7. It never changes the orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool
open Stride (lane Cursor)

def next (x : Row) (r : Cursor) : Cursor :=
  let y := run x r.t
  if empty y r.b then r else ⟨r.t+ticks y r.b,move y r.b⟩

def walk (x : Row) : Cursor → Nat → Cursor
  | r,0 => r
  | r,i+1 => walk x (next x r) i

def scan (r : Nat) (a : Bool) := walk (seed r a) ⟨235,0⟩
def source (r : Nat) (a : Bool) := iterateSource CTS.next (start r a)
def time (i : Nat) := 235+1677*i

variable {x : Row} {i k t : Nat} {a : Bool} {c : CTS.Config program}

theorem walkAdd (x : Row) (r : Cursor) (j k : Nat) :
    walk x r (j+k)=walk x (walk x r j) k := by
  induction j generalizing r
  · rw [Nat.zero_add];rfl
  case succ j ih =>
    rw [Nat.succ_add,walk]
    exact ih _

theorem sourceAdd (c : CTS.Config program) (j k : Nat) :
    iterateSource CTS.next c (j+k)=iterateSource CTS.next (iterateSource CTS.next c j) k := by
  induction j generalizing c
  · rw [Nat.zero_add];rfl
  case succ j ih =>
    rw [Nat.succ_add,iterateSource]
    exact ih _

theorem follow (x : Row) (r : Cursor) (h : Running c (run x r.t) r.b) (j : Nat) :
    Running (iterateSource CTS.next c j) (run x (walk x r j).t) (walk x r j).b := by
  induction j generalizing c r with
  | zero => exact h
  | succ j ih =>
    rw [walk,iterateSource]
    apply ih
    rw [next]
    split
    next e =>
      have l := h.correct.halted.mp e
      rw [CTS.halted] at l
      rw [CTS.next,l]
      exact h
    next e =>
      rw [run_add]
      exact (h.advance (fun f=>e (h.correct.halted.mpr f))).2.1

theorem full {w : List Bool} (h : supported w) (j : Nat) :
    let y := code.row w
    let r := walk y ⟨235,0⟩ j
    Correct (run y r.t) r.b (iterateSource CTS.next (CTS.initial program w) j) := by
  obtain ⟨r,a,l,rfl⟩ := h
  rw [encoded,(parse r a).1,(parse r a).2]
  exact (follow (seed r a) ⟨235,0⟩ (initial r a l) j).correct

theorem nextA (h : Frame (run x t) .a i k a) (l : ¬CTS.halted (state .a i k a)) :
    next x ⟨t,lane i⟩=⟨t+5,lane i⟩ := by
  have e : empty (run x t) (lane i)=false := Bool.eq_false_iff.mpr
    fun v=>l (h.correct.halted.mp v)
  simp only [next,ticks,move,h.mode,e];rfl

theorem nextB (h : Frame (run x t) .b i k a) :
    next x ⟨t,lane i⟩=⟨t+6,lane i⟩ := by
  simp only [next,empty,ticks,move,h.mode];rfl

theorem nextC (h : Frame (run x t) .c i k a) :
    next x ⟨t,lane i⟩=⟨t+6,lane i⟩ := by
  simp only [next,empty,ticks,move,h.mode];rfl

theorem nextD (h : Frame (run x t) .d i (k+1) a) :
    next x ⟨t,lane i⟩=⟨t+1660,lane (i+1)⟩ := by
  rw [show lane (i+1)=lane i+533 by unfold lane;omega]
  simp only [next,empty,ticks,move,h.mode,h.initial.h];rfl

theorem nextLive (h : Frame (run x t) .d i 0 true) :
    next x ⟨t,lane i⟩=⟨t+9,lane i⟩ := by
  simp only [next,empty,ticks,move,h.mode,h.last.h];rfl

theorem ordinary (h : Frame (run x t) .a i (k+1) a) :
    walk x ⟨t,lane i⟩ 4=⟨t+1677,lane (i+1)⟩ ∧
    iterateSource CTS.next (state .a i (k+1) a) 4=state .a (i+1) k a ∧
    Frame (run x (t+1677)) .a (i+1) k a := by
  have b := h.nextB h.bar
  rw [←run_add] at b
  have c := b.nextC
  rw [←run_add] at c
  have d := c.nextD
  rw [←run_add] at d
  refine ⟨?_,?_,?_⟩
  · rw [walk,nextA h h.bar,walk,nextB b,walk,nextC c,walk,nextD d];rfl
  · rw [iterateSource,push,iterateSource,shift,iterateSource,skip,iterateSource,consume]
    rfl
  have u := d.slide
  rwa [←run_add,show t+5+6+6+1660=t+1677 by omega] at u

theorem atLap (r : Nat) (a : Bool) (h : ok r a) (j : Nat) (l : j≤limit r a) :
    scan r a (4*j)=⟨time j,lane j⟩ ∧
    source r a (4*j)=state .a j (limit r a-j) a ∧
    Frame (run (seed r a) (time j)) .a j (limit r a-j) a := by
  induction j with
  | zero =>
    exact ⟨rfl,entry _ _,loaded _ _ h⟩
  | succ j ih =>
    obtain ⟨d,e,f⟩ := ih (by omega)
    rw [show limit r a-j=limit r a-(j+1)+1 by omega] at f e
    obtain ⟨p,u,g⟩ := ordinary f
    unfold scan at d
    unfold source at e
    rw [show 4*(j+1)=4*j+4 by omega,show time (j+1)=time j+1677 by unfold time;omega]
    exact ⟨by rw [scan,walkAdd,d,p],by rw [source,sourceAdd,e,u],g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spool
