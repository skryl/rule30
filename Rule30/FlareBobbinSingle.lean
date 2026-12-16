import Rule30.FlareBobbinLoad
import Rule30.CompassQueueFlareResendDrainResult

/-! One X/Y record followed by a zero. The X input generates a fresh 3, the Y input renews a 2 forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Single

open Fast (Clock Top)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (Digit Tape pop put scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {s y : Memory} {k i j t n : Nat}

open ForwardLoom.Bobbin.Fifo (load)
open Port (Rest firstPulse)
open Resend (opened)
open Resend.Train (packet)
open Ruler (frame)

def tape (b : Bool) := ForwardLoom.Bobbin.Fifo.load [b]
def initial (b : Bool) := scan 0 (tape b)
def x (n : Nat) (b : Bool) := board n (initial b)
def c (n : Nat) (b : Bool) := clock n (initial b)
def u (n : Nat) (b : Bool) := run (x n b) 29

def exhausts (b : Bool) :=
  ∃ t,HiddenTile.Ivy.Fifo.line ForwardLoom.Bobbin.source (tape b) t=[]

theorem loop (i : Nat) : after (initial true) i=⟨1,[2]⟩ := by
  induction i with
  | zero => rfl
  | succ i ih => rw [after,ih];rfl

theorem outcomes (b : Bool) : exhausts b ↔ b=false := by
  rw [exhausts,ForwardLoom.Bobbin.Fifo.halt,draining]
  change (∃ k,(after (initial b) k).ones=[]) ↔ _
  cases b
  · exact iff_of_true ⟨2,rfl⟩ rfl
  exact iff_of_false (by rintro ⟨i,h⟩;rw [loop] at h;contradiction) (by decide)

theorem written :
    initial false=⟨1,[1]⟩ ∧ initial true=⟨1,[2]⟩ ∧
    after (initial false) 1=⟨1,[3]⟩ ∧ after (initial false) 2=⟨2,[]⟩ ∧
    time (initial false) 1=129 ∧ time (initial false) 2=265 ∧
    time (initial true) 1=273 := by
  decide +kernel

theorem sourceTimes :
    (∀ i : Fin 12, HiddenTile.Ivy.Fifo.line ForwardLoom.Bobbin.source
      (tape false) i.val≠[]) ∧
    HiddenTile.Ivy.Fifo.line ForwardLoom.Bobbin.source (tape false) 12=[] ∧
    ForwardLoom.Bobbin.Fifo.read (tape false) 2=after (initial false) 1 ∧
    ForwardLoom.Bobbin.Fifo.read (tape false) 9=after (initial false) 2 := by
  decide +kernel

variable (n : Nat) (b : Bool)

theorem install : (code n).row (tape b)=x n b := placed n _

theorem lowTop : Top (x n b) (site n) (fuel (initial b)) := top n _

theorem highRest : Rest (u n b) (site (n+1)) := built ..

theorem visit :
    Visit (c n false) 0 ∧ Visit (c n false) 129 ∧ Visit (c n false) 265 ∧
    parse (c n false) ((c n false).row 129) 1 ⟨1,[3]⟩=true ∧
    parse (c n false) ((c n false).row 265) 2 ⟨2,[]⟩=true ∧
    ¬EmptyPair (c n false) ((c n false).row 129) 1 ∧
    EmptyPair (c n false) ((c n false).row 265) 2 ∧
    ¬∃ d,Move (c n false) ((c n false).row 265) d := by
  have e : (c n false).E=age 0 (initial false) := rfl
  have a : Visit (c n false) 129 :=
    .later (u:=0) (d:=129) .initial (((moves e 0).2 129).mpr ⟨by decide,by decide,rfl⟩)
  have g : Visit (c n false) 265 :=
    .later (u:=129) (d:=136) a (((moves e 1).2 136).mpr ⟨by decide,by decide,rfl⟩)
  refine ⟨.initial,a,g,((moves e 1).1 1 _).mpr ⟨rfl,rfl⟩,
    ((moves e 2).1 2 _).mpr ⟨rfl,rfl⟩,?_,?_,?_⟩
  · exact fun p => (show (after (initial false) 1).ones≠[] by decide)
      ((emptyAt (reached e 1).1).mp p)
  · exact (emptyAt (reached e 2).1).mpr rfl
  exact fun p => (transition (reached e 2)).1.mp p rfl

theorem productive (i : Nat) :
    let v := (c n true).row (time (initial true) i)
    Visit (c n true) (time (initial true) i) ∧
    parse (c n true) v i ⟨1,[2]⟩=true ∧
    (∃ d,Move (c n true) v d) ∧ ¬EmptyPair (c n true) v i := by
  have e : (c n true).E=age 0 (initial true) := rfl
  have f : (after (initial true) i).ones≠[] := by rw [loop];decide
  refine ⟨?_,((moves e i).1 _ _).mpr ⟨rfl,(loop i).symm⟩,
    (transition (reached e i)).1.mpr f,fun p => f ((emptyAt (reached e i).1).mp p)⟩
  exact (progress e i).resolve_right (fun p => (show true≠false by decide)
    ((outcomes true).mp ((halt (tape true) e).mpr p)))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Single
