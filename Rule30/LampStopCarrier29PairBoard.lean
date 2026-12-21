import Rule30.LampStopCarrier29PairJobs
import Rule30.LampStopCarrier29MeterBoard

/-! Fixed-exterior launch with no shared preparation between independent count bits and the western commands. -/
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

def cells : List Op → Nat → Nat → Bool
  | [],_,_ => false
  | o::v,p,j => if j<o.span then (o.word p).testBit j else cells v (p+o.shift) (j-o.span)

def length : List Op → Nat
  | [] => 0
  | o::v => o.span+length v

def row (w : List Bool) (u : List Job) : Row := fun j =>
  if j≤ -↑(port w) then cells (slots u) (offset w) (-j-↑(port w)).toNat else board true w j

def cut (w : List Bool) (u : List Job) := port w+span u
def phase (w : List Bool) (u : List Job) := offset w+shift u
def nominal (w : List Bool) (u : List Job) := 6+488*w.length+delay u
def time (w : List Bool) (u : List Job) := nominal w u+29*(w.count true+gain u)

variable {x : Row} {n p : Nat} {v : List Op}

theorem place (h : ∀j : Nat,x (-↑(n+j:Nat))=cells v p j) : Stack x n p v := by
  induction v generalizing n p with
  | nil => trivial
  | cons o v ih =>
    refine ⟨?_,ih ?_⟩
    · intro j k
      rw [h,cells,if_pos k]
    intro j
    rw [Nat.add_assoc,h,cells,if_neg (by omega),show o.span+j-o.span=j by omega]

theorem left (w : List Bool) (u : List Job) (j : Int)
    (l : j≤-↑(port w+length (slots u):Nat)) : row w u j=false := by
  have f (v : List Op) (p i : Nat) (h : length v≤i) : cells v p i=false := by
    induction v generalizing i p with
    | nil => rfl
    | cons o v ih =>
      rw [length] at h
      rw [cells,if_neg (by omega),ih _ _ (by omega)]
  rw [row,if_pos (by omega),f _ _ _ (by omega)]

theorem right (w : List Bool) (u : List Job) (j : Int) (l : 19≤j) :
    row w u (j+35)=row w u j := by
  rw [row,row,if_neg (by omega),if_neg (by omega),east_period _ _ _ l]

theorem initial (w : List Bool) (u : List Job) :
    Arrival (row w u) (port w) (offset w) (date w) ∧ Stack (row w u) (port w) (offset w) (slots u) := by
  have a := (visit w []).1
  rw [List.append_nil] at a
  refine ⟨Meter.same a (fun _ l => if_neg (by omega)),place ?_⟩
  intro j
  rw [row,if_pos (by omega),show (-(-↑(port w+j:Nat))-↑(port w):Int).toNat=j by omega]

theorem append (u v : List Job) : slots (u++v)=slots u++slots v := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,slots,slots,ih,List.append_assoc]

theorem result (w : List Bool) (u v : List Job) :
    Arrival (row w (u++v)) (cut w u) (phase w u) (time w u) ∧
    Stack (row w (u++v)) (cut w u) (phase w u) (slots v) := by
  obtain ⟨a,d⟩ := initial w (u++v)
  rw [append] at d
  have f := execute u a (by unfold port;omega) d
  rw [show date w+delay u+29*gain u=time w u by unfold time nominal date cost;omega] at f
  exact f

theorem contact (w : List Bool) (u v : List Job) (a : Job) (r : Nat) (l : r≤a.weight) :
    Signal (row w (u++a::v)) (cut w u+328+481*r) (phase w u+2+4*r)
      (nominal w u+230+344*r+29*(w.count true+gain u+r*a.bit.toNat)) (some a.bit) := by
  obtain ⟨h,d⟩ := result w u (a::v)
  rw [slots] at d
  have g := at_use r h (by unfold cut port;omega) d l
  rw [show time w u+230+344*r+29*(r*a.bit.toNat)=
      nominal w u+230+344*r+29*(w.count true+gain u+r*a.bit.toNat) by unfold time;omega] at g
  exact g

theorem declaration (w : List Bool) (u v : List Job) (a : Job) (j : Nat) (l : j<328) :
    row w (u++a::v) (-↑(cut w u+j:Nat))=((Op.load a.bit).word (phase w u)).testBit j :=
  (result w u (a::v)).2.1 j l

end Rule30.LampStop.Carrier29.Pair
