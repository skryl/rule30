import Rule30.SelectorWeightedPins
import Rule30.GridRevisitVisitQuadPulseBeatMeetConvert

/-!
A single occurrence of each little-endian input literal issues a pulse
count at a common place and date. Payload cells following the conversion
are restored, so a downstream circuit can be chosen independently.
-/
namespace Rule30.Selector.Weighted
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s a : Tape} {n i j k m u r : Nat} {b c d : Bool} {w : List Nat}
open Grid.Revisit.Visit
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
open Ruler (frame)
open Three (western)
open Quad.Pulse.Beat.Toggle.Meet (fence)

def board (w : List Nat) (a s : Tape) : Row :=
  RingScan.row (seed w a (Reset.setup s))

def ticks (w : List Nat) := date w+240
def cut (w : List Nat) := ray w+354

theorem west (x : Tape) (t : Nat) :
    western (frame (RingScan.row x) t)=steps x t := by
  funext i
  rw [←RingScan.run_eq,western,Ruler.frame,RingScan.atTime,Cascade.frame]
  congr 1
  omega

theorem shows {t : Nat} {v : Trace} (hn : 2≤n) (h : Future (steps x t) n v) :
    Quad.Pulse.Beat.Toggle.Shows (frame (RingScan.row x) t) n v := by
  intro j l
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at e
  subst n
  rw [←Quad.Pulse.Beat.Toggle.sample h l,Growth.decode,←steps_add,←west,
    Quad.Pulse.Beat.Toggle.trit,←Ruler.add,western,western,
    show (2-↑(r+2:Nat):Int)= -↑r by omega,
    show (1-↑(r+2:Nat):Int)= -↑(r+1:Nat) by omega]

theorem prepared (w : List Nat) (a s : Tape) :
    Future (steps (seed w a (Reset.setup s)) (ticks w)) (cut w)
      ((stack (total w a)).reverse++fence) ∧
    drop (steps (seed w a (Reset.setup s)) (ticks w)) (cut w)=s := by
  obtain ⟨h,p⟩ := port w a (Reset.setup s)
  rw [ticks,cut,steps_add]
  exact Reset.convert (by unfold ray;omega) h p

theorem full (w : List Nat) (a s : Tape) :
    Reset.Stored (frame (board w a s) (ticks w)) (cut w) (total w a) ∧
    drop (western (frame (board w a s) (ticks w))) (cut w)=s := by
  obtain ⟨h,p⟩ := prepared w a s
  rw [board,west]
  exact ⟨shows (by unfold cut;omega) h,p⟩

def wire (w : List Nat) (p : Int) :=
  if p≤ -168 then pins w ((-p).toNat-168) else none

def site (w : List Nat) (j : Nat) : Int := -↑(168+offset w j:Nat)

theorem wire_eq {p : Int} : wire w p=some j ↔ j<w.length ∧ p=site w j := by
  unfold wire site
  split
  · rw [wires]
    omega
  simp
  omega

theorem wired (w : List Nat) (s : Tape) (p : Int) :
    Wire (wire w p) (fun a => board w a s p) := by
  unfold wire board RingScan.row seed
  by_cases e : p>0
  · simp only [if_pos e,if_neg (show ¬p≤ -168 by omega)]
    exact constant _
  simp only [if_neg e]
  by_cases l : p≤ -168
  · simp only [if_pos l]
    generalize hx : (-p).toNat=n
    obtain ⟨r,q⟩ := Nat.exists_eq_add_of_le (show 168≤n by omega)
    rw [q,show 168+r-168=r by omega]
    have draw (t : Tape) : steps (pad t) 8 (168+r)=image t r :=
      congrFun (display t) r
    simp only [draw]
    exact drawLine _ _ _
  rw [if_neg l]
  exact fun _ _ => header _ _ (by omega)

theorem raw (w : List Nat) (a s : Tape) (l : j<w.length) :
    board w a s (site w j)=a j := by
  have h := wired w s (site w j)
  rw [wire_eq.mpr ⟨l,rfl⟩] at h
  exact h a

theorem single (w : List Nat) (a s : Tape) (l : j<w.length) (b : Bool) (p : Int) :
    board w (fun k => if k=j then b else a k) s p=
      if p=site w j then b else board w a s p := by
  by_cases q : p=site w j
  · rw [if_pos q,q,raw w _ s l,if_pos rfl]
  rw [if_neg q]
  have h := wired w s p
  cases e : wire w p with
  | none => rw [e] at h;exact h _ _
  | some k =>
    rw [e] at h
    have u : k≠j := by intro z;subst k;exact q (wire_eq.mp e).2
    exact (h _).trans ((if_neg u).trans (h a).symm)

end Rule30.Selector.Weighted
