import Rule30.TrackPairReadSingleOpen

/-! The header's western edge is 1101 at odd ages and 1100 at
positive even ages. Two pauses reveal the low cells behind it. -/
namespace Rule30.TrackPairRead.Single
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open TrackFlag.Walk (date valid wins)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

def front (p : CTS.Program) (t : Nat) (i : Int) :=
  frame (panel p).e.seed t (-2*↑t+i)

theorem step (p : CTS.Program) (t : Nat) (i : Int) :
    front p (t+1) i=localRule (front p t (i-2)) (front p t (i-1)) (front p t i) := by
  unfold front
  rw [TrackFlag.Walk.update,show -2*↑(t+1:Nat)+i+1= -2*↑t+(i-1) by omega,
    show -2*↑(t+1:Nat)+i+2= -2*↑t+i by omega,show -2*↑(t+1:Nat)+i= -2*↑t+(i-2) by omega]

theorem start (p : CTS.Program) (t : Nat) :
    front p t 0=true ∧ ∀i,i<0 → front p t i=false := by
  have b := (panel p).e.start.after t
  change Center.Edge (run (panel p).e.seed t) (0-↑t) at b
  constructor
  · rw [front,frame,show -2*↑t+0+↑t=(0:Int)-↑t by omega,b.1]
  intro i l
  exact b.2 _ (by omega)

variable {p : CTS.Program} {e : Nat} {w : Word}

theorem edgeBits (a : Begins p) (t : Nat) (l : 0<t) :
    front p t 1=true ∧ front p t 2=false ∧ front p t 3=decide (t%2=1) := by
  cases t with
  | zero => omega
  | succ n =>
    clear l
    induction n with
    | zero =>
      have z : front p 0 1=false := a.1
      have u : front p 0 2=true := a.2
      rw [step,step,step,(start p 0).2 _ (by decide),
        show (1:Int)-1=0 by decide,show (2:Int)-2=0 by decide,show (2:Int)-1=1 by decide,
        show (3:Int)-2=1 by decide,show (3:Int)-1=2 by decide,(start p 0).1,z,u]
      simp [localRule]
    | succ n ih =>
      rw [step p (n+1) 1,step p (n+1) 2,step p (n+1) 3,(start p (n+1)).2 _ (by decide),
        show (1:Int)-1=0 by decide,show (2:Int)-2=0 by decide,show (2:Int)-1=1 by decide,
        show (3:Int)-2=1 by decide,show (3:Int)-1=2 by decide,(start p (n+1)).1,ih.1,ih.2.1,ih.2.2]
      by_cases h : (n+1)%2=1
      · simp [localRule,h,show (n+1+1)%2≠1 by omega]
      simp [localRule,h,show (n+1+1)%2=1 by omega]

theorem arrival (g : valid p e) (h : wins p w e) (j : Nat) (b : j≤2) :
    view p ((Queue.code p).row w) (finish p e+1+j)=front p (span p e+2+j) (↑j+1) := by
  -- The departure taps are two cells farther west than the opening.
  rw [atRay (after g j b)]
  have r := Serial.deep (panel p) (TrackFlag.Walk.exponent e)
  have z : (panel p).source=(-2:Int) := rfl
  have x : Shift.same (frame ((Queue.code p).row w) (date p e)) (frame (panel p).e.seed 1)
      (ray p e-3) := by
    intro i l
    have q : (panel p).tap (TrackFlag.Walk.exponent e)<i := by
      have := big g
      have := small p e
      unfold ray depth span at l
      unfold TrackFlag.Walk.exponent at r ⊢
      omega
    have u := (panel p).periodic 0 (TrackFlag.Walk.exponent e) 3 i q
    rw [Nat.zero_add,Nat.mul_comm _ 3,(panel p).fromSeed 0,Nat.mul_zero,Nat.zero_add] at u
    rw [TrackFlag.Walk.snapshot,TrackFlag.Walk.winning g h]
    exact u
  have f := Shift.forward x (span p e+1+j) (ray p e-1-↑j) (by omega)
  rw [←Ruler.add,←Ruler.add,show date p e+(span p e+1+j)=finish p e+1+j by unfold finish;omega,
    show 1+(span p e+1+j)=span p e+2+j by omega] at f
  rw [f,front,show ray p e-1-↑j= -2*↑(span p e+2+j:Nat)+(↑j+1) by unfold ray depth;omega]

theorem closeMark (a : Begins p) (g : valid p e) (h : wins p w e) :
    mark (view p ((Queue.code p).row w)) (finish p e+1) := by
  have z := room p e
  have u : date p e+6≤finish p e := by unfold finish span;omega
  refine ⟨by omega,quiet g h _ (by omega) (by omega),quiet g h _ (by omega) (by omega),?_,?_,?_⟩
  · exact (arrival g h 0 (by decide)).trans (edgeBits a _ (by omega)).1
  · exact (arrival g h 1 (by decide)).trans (edgeBits a _ (by omega)).2.1
  rw [arrival g h _ (by decide),show ((↑(2:Nat):Int)+1)=3 by decide,
    (edgeBits a _ (by omega)).2.2,decide_eq_false (by unfold span;omega)]

end Rule30.TrackPairRead.Single
