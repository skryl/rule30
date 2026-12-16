import Rule30.QueueVetoBobbinDates

/-! Swap a full Bobbin table for the eastern header. Pad the
unchanged selector drive through the edge of its response cone.
Only width-dependent periodic header evolution is needed there. -/
namespace Rule30.QueueVeto.Bobbin
open ForwardLoom.Bobbin (X Y copies zeros)
open ForwardLoom.Bobbin.Fifo (scan children phase sweep printed load)
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Ruler (frame)
open Parity (total odd)
open Window (parity invert)
set_option maxRecDepth 8192

def labels : Word → Word
  | [] => [false,false]
  | b::w => b::b::b::b::b::labels w

def crown (n : Nat) : Int := 2*↑(resolve n)+3
def top (n : Nat) : Row := fun i => socket.base (i-crown n)
def padding (n k : Nat) := frame (Window.top (width n)) (opening n k%Window.rate)
def plate (w : Word) (k : Nat) : Row := fun i =>
  if i<Frontier.crown (width w.length) then Window.layout (labels w) i
  else padding w.length k i

variable (w : Word) (k : Nat)

def line := Copper.stitch (top w.length) (plate w k) (crown w.length) (opening w.length k)
def impact (t : Nat) := frame (line w k) (release w.length k+t)
def signal := frame (line w k) (release w.length k)

theorem labelLength : (labels w).length=width w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [labels,List.length_cons,ih];unfold width;omega

theorem votes : total (labels w)=5*total w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [labels,total,ih];omega

theorem ballot : parity (labels w)=parity w := by
  rw [parity,parity,votes,odd,odd,show 5*total w%2=total w%2 by omega]

theorem atStart (i : Int) :
    Window.scanned (labels w) (offset w.length k) i=plate w k i := by
  let n := w.length
  let m := width n
  let j := offset n k
  have e : Window.opening (labels w).length j=opening n k := by rw [labelLength];rfl
  rw [Window.scanned,e,plate]
  split
  · rename_i h
    rw [←e]
    exact Copper.lower _ _ _ _ _ (by rw [labelLength];exact h)
  rename_i h
  have l : Frontier.crown (labels w).length≤i := by rw [labelLength];omega
  let c := Window.baseClock (labels w) j
  let t := opening n k
  have y : ∀r≥Frontier.crown (labels w).length,
      frame (Window.line (labels w) j) (Window.rate*(t/Window.rate)) r=
      Window.line (labels w) j r := c.fixed _
  have z : t=Window.rate*(t/Window.rate)+t%Window.rate :=
    (Nat.div_add_mod _ _).symm
  change frame (Window.line (labels w) j) t i=frame (Window.top m) (t%Window.rate) i
  conv => lhs;rw [z,Ruler.add]
  rw [Ruler.same y _ _ l,
    Ruler.same (Window.header (labels w) j) _ _ l,labelLength]

theorem through (t : Nat) (i : Int) (l : i<3-2*↑t) :
    impact w k t i=Window.impact (labels w) (offset w.length k) t i := by
  rw [impact,Window.impact,labelLength,←release,←opened,Nat.add_assoc]
  conv => lhs;rw [Ruler.add]
  conv => rhs;rw [Ruler.add]
  rw [frame,frame]
  apply light_cone
  intro j _ h
  have g := atStart w k j
  rw [Window.scanned,labelLength] at g
  rw [line,Copper.lower _ _ _ _ j (by unfold crown;omega)]
  exact g.symm

theorem gap (n : Nat) : 0<flight n ∧ cutAt n≤ -2 := Window.gap _

theorem blank (t : Nat) (i : Int) (l : cutAt w.length≤i) (h : i< -2*↑t) :
    impact w k t i=false := by
  rw [through _ _ _ _ (by omega)]
  exact Window.blank _ _ _ _ (by rw [labelLength];exact l) h

theorem levels (t : Nat) (p : 0<t) (u : t≤flight w.length)
    (i : Int) (l : -2*↑t≤i) (h : i≤ -2*↑t+1) : impact w k t i=parity w := by
  rw [through _ _ _ _ (by omega),Window.levels _ _ _ p (by rw [labelLength];exact u) _ l h,ballot]

end Rule30.QueueVeto.Bobbin
