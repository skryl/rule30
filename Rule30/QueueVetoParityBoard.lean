import Rule30.QueueVetoParityTiming

/-! One bounded placement calculation per input. The chosen
number of return links depends only on the input width. -/
namespace Rule30.QueueVeto.Parity
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)

def bias (n : Nat) := offset (finish n)
def atSite (n : Nat) : Int := 41*↑(reserve n)+31

variable (w : Word) (b : Bool)

def pin := ref.tap (cursor w+1)
def station := Copper.port (pin w) (date w b)
def site := station w b-41*↑(reserve w.length)
def preload := bias w.length+stride w b*entry w b
def initial := ref.row (preload w b)
def bare := Copper.plug (initial w b) (pin w) (date w b)
def start := Copper.place (bare w b) (site w b)
def contact := run (start w b) (date w b)

theorem limit : pin w≤0 := by
  rw [pin,Clock.tap,show ref.d=0 from rfl]
  omega

theorem retain (t : Nat) (i : Int) (l : pin w≤i) :
    frame (bare w b) t i=ref.row (preload w b+t) i := by
  rw [ref.add,show ref.P=1 from rfl,Nat.one_mul]
  exact Ruler.same (Copper.upper _ _ _ _) _ _ l

theorem header (i : Int) (l : 0≤i) : bare w b i=anchor i := by
  rw [bare,Copper.plug,Copper.upper _ _ _ _ _ (Int.le_trans (limit w) l),
    initial,ref.fixed _ _ l]
  rfl

theorem aligned (t : Nat) (a : Shape (cursor w) (stride w b*entry w b+t) b) :
    frame (bare w b) t (pin w)=bit w b := by
  have e : cursor w<finish w.length := by have := small w;omega
  rw [retain _ _ _ _ (Int.le_refl _),preload,Nat.add_assoc]
  exact (selected e a).trans (by rw [parity];rfl)

theorem signal :
    Coupler.Panel (run (bare w b) (date w b)) (station w b) ∧
    run (bare w b) (date w b) (station w b+31)=bit w b := by
  refine ⟨(Copper.fit ..).1,?_⟩
  rw [station,Copper.port,show pin w-31+↑(date w b)+31=pin w+↑(date w b) by omega]
  exact aligned w b _ (captureShape w b)

theorem physicalSite : site w b+atSite w.length=station w b+31 := by
  unfold site atSite
  omega

theorem value : contact w b (atSite w.length)=bit w b := by
  rw [contact,start,Copper.translate,physicalSite]
  exact (signal ..).2

theorem preserved (t : Nat) (i : Int) (l : ref.tap (cursor w)<i) :
    frame (bare w b) (stride w b*t) i=ref.row (bias w.length+entry w b+t) i := by
  have e : pin w<i := Int.lt_trans (ref.decrease _) l
  rw [retain _ _ _ _ (Int.le_of_lt e),preload,Nat.add_assoc,←Nat.mul_add,stride,Nat.add_mul,
    Nat.one_mul,Nat.mul_assoc (2^cursor w),←Nat.add_assoc,ref.periodic _ _ _ _ l,Nat.add_assoc]

end Rule30.QueueVeto.Parity
