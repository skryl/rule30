import Rule30.DoubleLiveRouteBounceCore

/-!
The extra instruction in the recharging loop is a genuine INC X.
It takes five ticks. Site 2 distinguishes that instruction from a halt
on a row whose central site is low. No external phase or instruction
counter is needed to decode any checkpoint.
-/
namespace Rule30.Two.Bounce
open Double.Live
open Drain (ys yMore taps active head carry)

inductive PC where
  | loop
  | test
  | gate
  | extra
  | inc
  | sink
  | stop
  deriving DecidableEq, Repr

def program : PC → Instr PC
  | .loop => .decY .test .gate
  | .test => .decX .extra .inc
  | .gate => .decX .stop .sink
  | .extra => .decY .loop .sink
  | .inc => .incX .loop
  | .sink => .decX .sink .sink
  | .stop => .halt

def control (z : Row) : PC :=
  if z 0 then
    if z (-1) then (if z (-65) then .test else .gate)
    else if z (-59) then (if z 1 then .loop else .extra) else .sink
  else if z 2 then .inc else .stop

def more (pc : PC) (z : Row) : Bool :=
  match pc with
  | .loop | .extra => yMore z
  | .test | .gate => z 1
  | .sink => z (-121)
  | _ => false

def follow (pc : PC) (v : Bool) : PC × Nat :=
  match pc with
  | .loop => (if v then .test else .gate,122)
  | .test => if v then (.extra,6) else (.inc,1)
  | .gate => if v then (.stop,1) else (.sink,262)
  | .extra => (if v then .loop else .sink,128)
  | .inc => (.loop,5)
  | .sink => (.sink,if v then 256 else 384)
  | .stop => (.stop,0)

def cue (z : Row) := follow (control z) (more (control z) z)

def Empty (i : Nat) (z : Row) := ∃ f, Fits z (xs i f) (fun _ => false)

inductive Rel : Config PC → Row → Prop
  | loop {i j z} (h : Ready i j z) : Rel ⟨.loop,i,j⟩ z
  | test {i j z} (h : Ready i (j+1) z) : Rel ⟨.test,i,j⟩ (run z 122)
  | gate {i z} (h : Ready i 0 z) : Rel ⟨.gate,i,0⟩ (run z 122)
  | extra {i j z} (h : Ready (i+1) (j+1) z) : Rel ⟨.extra,i,j⟩ (run z 128)
  | inc {j z} (h : Ready 0 (j+1) z) : Rel ⟨.inc,0,j⟩ (run z 123)
  | sink {i z} (h : Empty i z) : Rel ⟨.sink,i,0⟩ z
  | stop {i z} (h : Ready (i+1) 0 z) : Rel ⟨.stop,i,0⟩ (run z 123)

variable {s : Config PC} {z : Row} {i j : Nat}

theorem Ready.command (h : Ready i j z) :
    control (run z 122)=if 0<j then .test else .gate := by
  obtain ⟨f,_,h,_⟩ := h
  obtain ⟨a,b⟩ := active h (by simp [ys,unary])
  have c : run z 122 (-65)=decide (0<j) :=
    (taps h (even i f 0) (even i f 1) (by simp [ys,unary]) (by simp [ys,unary])).2
  simp only [control,a,b,c,if_true,decide_eq_true_eq]

theorem Ready.choice (h : Ready i j z) :
    control (run z 123)=if 0<i then .stop else .inc := by
  obtain ⟨_,_,h,_⟩ := h
  have c : run z 123 0=false := ((h.heads 1).2.2.1).trans (by simp [ys,unary])
  have a : run z 123 2=(!decide (0<i)) :=
    (h.heads 1).2.2.2.2.trans (congrArg Bool.not (first _ _))
  simp only [control,a,c,Bool.false_eq_true,if_false]
  by_cases g : 0<i <;> simp [g]

theorem label (h : Rel s z) : control z=s.pc := by
  cases h with
  | loop h =>
    obtain ⟨_,_,h,l⟩ := h
    obtain ⟨a,b,c⟩ := head h
    simp [control,a,b,c,l,ys,unary]
  | test h => simp [h.command]
  | gate h => simp [h.command]
  | extra h =>
    obtain ⟨_,g⟩ := h.middle
    obtain ⟨a,b,c⟩ := head g
    obtain ⟨f,_,h,_⟩ := h
    have s := carry h 1 (by simp [ys,unary])
    rw [first,decide_eq_true (Nat.zero_lt_succ _)] at s
    change run _ 128 1=false at s
    simp [control,a,b,c,s,ys,unary]
  | inc h => simp [h.choice]
  | stop h => simp [h.choice]
  | sink h =>
    obtain ⟨_,g⟩ := h
    obtain ⟨a,b,c⟩ := head g
    simp [control,a,b,c]

theorem Empty.x (h : Empty i z) : z (-121)=decide (0<i) := by
  obtain ⟨f,h⟩ := h
  rw [(Route.raw h).2.2.1,show xs i f 0=false from even i f 0,first]
  exact Bool.xor_false _

theorem live (h : Rel s z) :
    match program s.pc with
    | .decX _ _ => more s.pc z=decide (0<s.x)
    | .decY _ _ => more s.pc z=decide (0<s.y)
    | _ => True := by
  cases h with
  | loop h => exact h.y
  | test h => exact h.x
  | gate h => exact h.x
  | extra h => exact h.extra
  | sink h => exact h.x
  | _ => trivial

theorem Empty.quiet (h : Empty i z) (t : Nat) :
    ¬(detector false).fires (run z t) := by
  obtain ⟨_,h⟩ := h
  rw [h.event];simp

theorem signal (h : Rel s z) : (detector false).fires z ↔ stopped program s := by
  cases h with
  | loop h => exact iff_of_false (h.quiet 0 (by omega)) (by intro k;contradiction)
  | test h => exact iff_of_false (h.quiet 122 (by omega)) (by intro k;contradiction)
  | gate h => exact iff_of_false (h.quiet 122 (by omega)) (by intro k;contradiction)
  | extra h => exact iff_of_false (h.quiet 128 (by omega)) (by intro k;contradiction)
  | inc h => exact iff_of_false (h.quiet 123 (by omega)) (by intro k;contradiction)
  | sink h => exact iff_of_false (h.quiet 0) (by intro k;contradiction)
  | stop h => exact iff_of_true ((h.fires 123).mpr ⟨rfl,.inl ⟨by omega,rfl⟩⟩) rfl

end Rule30.Two.Bounce
