import Rule30.ForwardLoomWeaveScore

/-! Each test carries three independent literals at fixed offsets.
The first sets the pulse phase. The next two compare with that phase
in the orbit. The normalized delay survives arbitrary later resets. -/
namespace Rule30.ForwardLoom.Mirror
open Weave Weave.Block
open Ruler (frame)

structure Test where
  a : Bool
  b : Bool
  c : Bool

def put (a : Bool) := if a then [erase,turn] else [turn,erase]
def packet (v : Test) := put v.a ++ triple v.b ++ triple v.c
def hits (v : Test) := (v.a==v.b).toNat + (v.a==v.c).toNat

def count (vs : List Test) := (vs.map hits).sum
def line (vs : List Test) := vs.flatMap packet
def blocks (vs : List Test) := line vs ++ [erase]

theorem reset (a s : Bool) :
    width (put a)=2535 ∧ offset (put a)=54 ∧ state (put a) s=a ∧
    wait s+time (put a) s=1952+wait a := by
  cases a <;> cases s <;> decide

theorem tests (v : Test) (s : Bool) :
    width (packet v)=10305 ∧ offset (packet v)=236 ∧ state (packet v) s=v.a ∧
    wait s+time (packet v) s=7890+34*hits v+wait v.a := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> cases s <;> decide

theorem line_size (vs : List Test) :
    width (line vs)=10305*vs.length ∧ offset (line vs)=236*vs.length := by
  induction vs with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih =>
    have g := tests v false
    rw [show line (v::vs)=packet v++line vs from rfl,
      width_add,offset_add,g.1,g.2.1,ih.1,ih.2,List.length_cons]
    omega

theorem line_time (vs : List Test) (s : Bool) :
    duration (line vs) s=7890*vs.length+34*count vs+wait (state (line vs) s) := by
  induction vs generalizing s with
  | nil => simp [duration,count,line,time,state]
  | cons v vs ih =>
    have g := (tests v s).2.2
    have k := ih v.a
    unfold duration at k
    rw [show line (v::vs)=packet v++line vs from rfl,duration,time_add,
      state_add,g.1,List.length_cons,show count (v::vs)=hits v+count vs by simp [count]]
    omega

theorem layout (vs : List Test) :
    width (blocks vs)=1293+10305*vs.length ∧ offset (blocks vs)=22+236*vs.length := by
  have h := line_size vs
  rw [blocks,width_add,offset_add,h.1,h.2,show width [erase]=1293 from rfl,
    show offset [erase]=22 from rfl]
  omega

theorem norm (vs : List Test) (s : Bool) :
    state (blocks vs) s=false ∧ duration (blocks vs) s=1697+7890*vs.length+34*count vs := by
  have k := line_time vs s
  unfold duration at k
  have z (c : Bool) : state [erase] c=false ∧ wait c+time [erase] c=1697 := by
    cases c <;> decide
  have g := z (state (line vs) s)
  rw [blocks,state_add,duration,time_add]
  exact ⟨g.1,by omega⟩

theorem first_literal {x : Row} {j : Int} {s : Bool}
    (u : List Test) (v : Test) (w : List Test)
    (h : Loaded x j (blocks (u++v::w))) (p : x (j+957)=s) :
    Hot (frame x (7890*u.length+34*count u+1952+wait v.a))
      (j-↑(10305*u.length+2535)) v.a (triple v.b++triple v.c++blocks w) := by
  rw [show blocks (u++v::w)=(line u++put v.a)++(triple v.b++triple v.c++blocks w)
    by simp [blocks,line,packet,List.flatMap_append,List.append_assoc]] at h
  have f := h.cross p
  have k := line_time u s
  unfold duration at k
  have d := reset v.a (state (line u) s)
  rw [width_add,d.1,(line_size u).1,state_add,d.2.2.1,duration,time_add,
    show wait s+(time (line u) s+time (put v.a) (state (line u) s))=
      7890*u.length+34*count u+1952+wait v.a by omega] at f
  exact f

end Rule30.ForwardLoom.Mirror
