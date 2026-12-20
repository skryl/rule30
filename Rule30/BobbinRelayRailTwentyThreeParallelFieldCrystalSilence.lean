import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalEternal
import Rule30.BobbinRelayRailTwentyThreeParallelFieldFixedPort
import Rule30.GridRevisitVisitQuadPulseBeatMeetConvert

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Every finite countdown can be prepared explicitly. A pure feed
has a high at every sampled time. The proof compares each finite
past cone to a sufficiently long countdown.
-/

namespace Field.Crystal
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}
open Rule30.Grid.Revisit.Visit
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (Shows)
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet

variable {y : Row} {b : Bool}
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat

def start (i : Nat) (b : Bool) (s : Tape) :=
  steps (Machine.Fixed.load (4*i+b.toNat) false (Lane.Reset.setup s)) 240

def port (i : Nat) (b : Bool) := 16+56*(4*i+b.toNat)+354

theorem ready (i : Nat) (b : Bool) (s : Tape) :
    source (start i b s) (port i b) i b ∧ drop (start i b s) (port i b)=s := by
  obtain ⟨p,d⟩ := Machine.Fixed.launch (4*i+b.toNat) false (Lane.Reset.setup s)
  exact Lane.Reset.convert (by omega) p d

private theorem shield (h : Future x n (stack k).reverse)
    (d : drop x n=s) (l : t≤12*k) :
    drop (steps x t) n=fillTrace (Toggle.strip t) s := by
  rw [Future,List.length_reverse,List.reverse_reverse,stack,train_size] at h
  have q : trace (steps x (12*k)) n (12*k)=Toggle.strip (12*k) := by
    rw [Toggle.multiple]
    exact h
  rw [Repeat.before,Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.early q l,d]

theorem before (h : source x n i b) (d : drop x n=s) (l : t≤12*(4*i+b.toNat)) :
    drop (steps x t) n=fillTrace (Toggle.strip t) s := by
  have f := (Live.split h).1
  apply shield (k:=4*i+b.toNat) _ d l
  rw [Future,List.length_reverse,List.reverse_reverse]
  exact f

theorem silent (hn : 2≤n) (h : ∀k, Shows y n (stack k).reverse)
    (d : drop (Three.western y) n=load stock) (j : Nat) :
    Rule30.run y (539+984*j) (-↑(n+177:Nat))=true := by
  let i := 21*(j+1)
  let m := 96*i
  have v := Lane.view y m
  have f := (v.history hn (u:=(stack (4*i)).reverse) (by
    rw [List.length_reverse,stack,train_size];unfold m;omega)).mpr (h _)
  have eq := shield (t:=539+984*j) f ((v.tail (w:=n) (by omega)).trans d) (by unfold i;omega)
  obtain ⟨p,a⟩ := ready i true (load stock)
  have c := before (t:=539+984*j) p a (by unfold i;omega)
  have e := sample (j:=j) (by unfold port;omega) p a (by unfold i;omega)
  rw [decide_eq_true (by unfold i;omega : 7*j<i),Bool.or_true] at e
  have g := congrFun (eq.trans c.symm) (716+984*j)
  rw [drop,drop,←Nat.add_assoc,←Nat.add_assoc (port _ _),e] at g
  rw [v.advance _ _ (by unfold m i;omega),Ruler.frame,
    show (↑m-(↑(m+n+716+984*j:Nat):Int)+↑(539+984*j : Nat))= -↑(n+177:Nat) by omega] at g
  exact g

end Field.Crystal

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
