import Rule30.BobbinLogicTailClock

/-! The divider starts at 3. Before it can finish it has to follow
one of eight ten-phase paths. Its low digit and any control words
are unconstrained in this calculation. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Clock
open Drift (Sends)
open Ages (unitWord units)
open Pulse.Lock (stable nextRow)
set_option Elab.async false
set_option maxRecDepth 40000

abbrev Front := Tape × Tape

def extend (p : Digit) (e : Front) : Front := (p::e.1,e.2)

def possible : Nat → Tape → List Front
  | 0,x => if x==unitWord || (Exact.sendFast 0 x).write==0 then [([],x)] else []
  | n+1,x =>
    if x==unitWord then [([],x)] else
    if (Exact.sendFast 0 x).write==0 then
      [0,1,2,3,4].flatMap fun p => (possible n (nextRow p x)).map (extend p)
    else []

theorem includes {n : Nat} {s x : Tape} (d : Sends s x s unitWord) :
    ∃g∈possible n x,∃u,s=g.1++u ∧ Sends u g.2 u unitWord := by
  induction n generalizing s x with
  | zero =>
    refine ⟨([],x),?_,s,rfl,d⟩
    cases s with
    | nil =>
      have a : x=unitWord := d.2
      simp [possible,a]
    | cons p s =>
      have a : (send 0 x).write=0 := (stable d).1
      simp [possible,Exact.sendFast.eq,a]
  | succ n ih =>
    by_cases j : x=unitWord
    · exact ⟨([],x),by simp [possible,j],s,rfl,d⟩
    cases s with
    | nil => exact False.elim (j d.2)
    | cons p s =>
      obtain ⟨a,b⟩ := stable d
      have z : (send 0 x).write=0 := a
      obtain ⟨g,t,u,e,f⟩ := ih b
      refine ⟨extend p g,?_,u,?_,f⟩
      · simp only [possible,beq_iff_eq,Exact.sendFast.eq,z,j,if_false,if_true,List.mem_flatMap]
        refine ⟨p,(show ∀i : Digit,i∈[0,1,2,3,4] by decide) _,?_⟩
        rw [nextRow,Exact.sendFast.eq]
        exact List.mem_map.mpr ⟨g,t,rfl⟩
      rw [e];rfl

def initial : Tape := [3,4,1,2,4,0,1,3,4,1,2,3,0,1,3,4,0,2,3,0,1,2,4,0,2]

def firstGroup : List Front :=
  [ ([3,2,1,3,0,0,2,0,0,4],
     [1,1,2,4,1,2,4,0,1,2,4,1,0,1,2,1,1,4,0]),
    ([3,2,1,3,0,3,4,2,4,1],
     [3,2,2,2,3,1,2,1,2,3,2,3,0,2,3,0,2,3,0,2,3,0,1,3,4,1,3,2,1,3,2]),
    ([3,2,1,3,0,3,4,2,4,3],
     [0,4,4,4,0,3,4,3,4,0,4,0,2,4,0,2,4,0,2,4,0,2,3,0,1,3,0,4,3,0,4]),
    ([3,2,1,3,0,3,4,4,4,0],
     [2,2,3,2,0,2,2,3,2,0,2,2,3,2,2,2,2,0,2,1,2,2,3,2,3,2,2,1,2]),
    ([3,2,1,3,0,3,4,4,4,4],
     [1,1,2,1,4,1,1,2,1,4,1,1,2,1,1,1,1,4,1,0,1,1,2,1,2,1,1,0,1]) ]

def secondGroup : List Front :=
  [ ([4,0,3,4,4,4,4,1,3,2],
     [3,1,0,2,3,0,2,2,3,4,1,3,3,4,0,4,4,0,2,2]),
    ([4,0,3,4,4,4,4,1,3,3],
     [4,2,1,3,4,1,3,3,4,0,2,4,4,0,1,0,0,1,3,3]),
    ([4,0,3,4,4,4,4,4,4,4],
     [1,1,4,1,1,1,2,1,1,4,1,1,4,1,1,4,1,1,0,1,1,4,1,1,4,1,1,0,1,1,1,0,1,1,1,2,1,1,1,2,1,1,4,1,1,0]) ]

set_option maxHeartbeats 4000000 in
theorem eight : possible 10 initial=firstGroup++secondGroup := by decide +kernel

def first (s : Tape) : Digit := s.headD 0

theorem groupFirst : ∀g∈firstGroup,∀s : Tape, first (g.1++s)=3 := by
  intro g h s
  simp only [firstGroup,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem groupSecond : ∀g∈secondGroup,∀s : Tape, first (g.1++s)=4 := by
  intro g h s
  simp only [secondGroup,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> rfl

theorem entering {s : Tape} (d : Sends (3::s) (units 5) (3::s) unitWord) :
    Sends s initial s unitWord := (stable d).2

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Clock
