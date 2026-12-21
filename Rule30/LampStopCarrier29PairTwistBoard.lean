import Rule30.LampStopCarrier29PairTwistSum

/-! Fixed exteriors, arbitrary independently encoded signs and fresh operands, and every intermediate physical pair. -/
namespace Rule30.LampStop.Carrier29.Pair
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Twist

def tape : List Piece → Nat → Nat → Bool
  | [],_,_ => false
  | q::v,p,j => if j<width q then (raw q p).testBit j else tape v (p+offsetBy q) (j-width q)

def extent : List Piece → Nat
  | [] => 0
  | q::v => width q+extent v

def install (w : List Bool) (u : List Group) : Row := fun j =>
  if j≤ -↑(port w) then tape (code u) (offset w) (-j-↑(port w)).toNat else board true w j

def checkpoint (w : List Bool) (u : List Group) := port w+displacement u
def atPhase (w : List Bool) (u : List Group) := offset w+shift u
def atTime (w : List Bool) (u : List Group) := date w+delay u
def base (w : List Bool) (u : List Group) := 6+488*w.length+nominal u

theorem outcome (w : List Bool) (u : List Group) :
    (atTime w u:Int)=base w u+29*((w.count true:Int)+sum u) := by
  unfold atTime base date cost
  have := signed u
  omega

theorem reserve {x : Row} {n p : Nat} {v : List Piece}
    (h : ∀j : Nat,x (-↑(n+j:Nat))=tape v p j) : Tape x n p v := by
  induction v generalizing n p with
  | nil => trivial
  | cons q v ih =>
    refine ⟨?_,ih ?_⟩
    · intro j k
      rw [h,tape,if_pos k]
    intro j
    rw [Nat.add_assoc,h,tape,if_neg (by omega),show width q+j-width q=j by omega]

theorem left (w : List Bool) (u : List Group) (j : Int)
    (l : j≤-↑(port w+extent (code u):Nat)) : install w u j=false := by
  have f (v : List Piece) (p i : Nat) (h : extent v≤i) : tape v p i=false := by
    induction v generalizing i p with
    | nil => rfl
    | cons o v ih =>
      rw [extent] at h
      rw [tape,if_neg (by omega),ih _ _ (by omega)]
  rw [install,if_pos (by omega),f _ _ _ (by omega)]

theorem right (w : List Bool) (u : List Group) (j : Int) (l : 19≤j) :
    install w u (j+35)=install w u j := by
  rw [install,install,if_neg (by omega),if_neg (by omega),east_period _ _ _ l]

theorem loaded (w : List Bool) (u : List Group) :
    Arrival (install w u) (port w) (offset w) (date w) ∧
    Tape (install w u) (port w) (offset w) (code u) := by
  have a := (visit w []).1
  rw [List.append_nil] at a
  refine ⟨Meter.same a (fun _ l => if_neg (by omega)),reserve ?_⟩
  intro j
  rw [install,if_pos (by omega),show (-(-↑(port w+j:Nat))-↑(port w):Int).toNat=j by omega]

theorem result (w : List Bool) (u v : List Group) :
    Arrival (install w (u++v)) (checkpoint w u) (atPhase w u) (atTime w u) ∧
    Tape (install w (u++v)) (checkpoint w u) (atPhase w u) (code v) := by
  obtain ⟨a,d⟩ := loaded w (u++v)
  rw [compose] at d
  exact advance u a (by unfold port;omega) d

theorem live (w : List Bool) (u v : List Group) (b : Bool) (a c : List Command) :
    Signal (install w (u++⟨b,a++c⟩::v)) (checkpoint w u+328+2488*a.length)
      (atPhase w u+2+22*a.length) (atTime w u+230+1834*a.length+29*added b a) (some b) ∧
    Tape (install w (u++⟨b,a++c⟩::v)) (checkpoint w u+328+2488*a.length)
      (atPhase w u+2+22*a.length) (lines c++([some .release]++code v)) := by
  obtain ⟨h,s⟩ := result w u (⟨b,a++c⟩::v)
  rw [code,Group.code] at s
  simp only [more,List.cons_append,List.append_assoc] at s
  obtain ⟨d,e⟩ := s
  exact runLines a (load (b:=b) h (by unfold checkpoint port;omega) d) (by omega) e

theorem halfway (w : List Bool) (u v : List Group) (b : Bool) (a c : List Command) (d : Command) :
    Signal (install w (u++⟨b,a++d::c⟩::v)) (checkpoint w u+328+2488*a.length+1244)
      (atPhase w u+2+22*a.length+11)
      (atTime w u+230+1834*a.length+29*added b a+917+29*charge b d.1) (some (!b)) := by
  obtain ⟨h,s⟩ := live w u v b a (d::c)
  rw [lines,pair,List.append_assoc,List.append_assoc] at s
  exact (carry h (by omega) s).1

end Twist
end Rule30.LampStop.Carrier29.Pair
