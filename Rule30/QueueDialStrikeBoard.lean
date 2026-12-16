import Rule30.QueueDialStrikeTiming

/-! Install the XOR train first, the eight-cell relay strictly west of its moving rank, then the lower Canal stock. The data ray is never overwritten. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Strike
open Pulse (Word)
open Fast (Clock Top)
open Ruler (frame)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Pad (program first second)
open QueueVeto
open QueueVeto.Frontier (train crown ref pin ready rank power command pulse reach half data)
open QueueVeto.Parity (bit odd total)
open CyclicScan
set_option maxRecDepth 4096

variable (w : Word) (b : Bool)

def stage := Copper.stitch (Frontier.train w b) (Frontier.train w b) (Frontier.crown w.length) (beginAt w b)
def tongue : Row := fun i => (234:Nat).testBit (i-low w b).toNat
def socket := Copper.stitch (stage w b) (tongue w b) (Frontier.pin w b) (pick w.length)
def bare := Copper.plug (socket w b) (low w b) (contact w.length)
def start := Copper.place (bare w b) (shift w b)
def input := frame (bare w b) (pick w.length)
def output := frame (bare w b) (contact w.length)
def movie (t : Nat) := run (start w b) t

theorem installed : frame (stage w b) (beginAt w b)=Frontier.train w b := by
  funext i
  by_cases h : i<Frontier.crown w.length
  · exact Copper.lower _ _ _ _ _ h
  rw [stage,Ruler.same (Copper.upper _ _ _ _) _ _ (by omega),Frontier.moving _ _ _ _ (by omega)]

theorem protectedAbove (i : Int) (l : Frontier.pin w b≤i) : bare w b i=stage w b i := by
  rw [bare,Copper.plug,Copper.upper _ _ _ _ _ (by unfold low;omega),socket,
    Copper.upper _ _ _ _ _ l]

theorem rail (i : Int) (l : Frontier.crown w.length≤i) : bare w b i=Frontier.train w b i := by
  rw [protectedAbove _ _ _ (Int.le_trans (Int.le_of_lt (Frontier.upper ..)) l),stage,Copper.upper _ _ _ _ _ l]

theorem loaded (t : Nat) (i : Int) (l : Frontier.pin w b≤i) :
    frame (bare w b) (beginAt w b+t) i=frame (Frontier.train w b) t i := by
  rw [Ruler.same (protectedAbove w b) _ _ l,Ruler.add,installed]

theorem staged (t : Nat) (i : Int) (l : Frontier.pin w b≤i) :
    frame (bare w b) (pick w.length+t) i=frame (Frontier.pulse w b) (lag w b+t) i := by
  rw [←(readyAt w b).1,Nat.add_assoc,Nat.add_assoc,loaded _ _ _ _ l,Ruler.add,Frontier.pulse]

theorem raw : input w b (Frontier.pin w b)=false ∧ frame (input w b) 1 (Frontier.pin w b)=Parity.bit w b := by
  have a := staged w b 0 _ (Int.le_refl _)
  rw [Nat.add_zero,Nat.add_zero,before] at a
  refine ⟨a,?_⟩
  rw [input,←Ruler.add,staged _ _ _ _ (Int.le_refl _),value]

theorem strip : basic (input w b) (low w b) := by
  intro i h
  rw [input,bare,Copper.plug,Ruler.same (Copper.upper _ _ _ _) _ _ (by omega),socket,
    Copper.lower _ _ _ _ _ (by unfold low;omega),tongue,show low w b+↑i-low w b=↑i by omega]
  simp

theorem atSocket : output w b (low w b)=Parity.bit w b := by
  rw [output,contact,Ruler.add,←input,(strip w b).path.2,show low w b+8=Frontier.pin w b by unfold low;omega]
  exact (raw ..).2

theorem panel : Coupler.Panel (run (bare w b) (contact w.length)) (station w b) :=
  (Copper.fit ..).1

theorem observe (t : Nat) (i : Int) :
    movie w b t (point w b t i)=frame (bare w b) t i := by
  rw [movie,start,Copper.translate,point,frame]
  congr 1
  omega

theorem measured :
    movie w b (pick w.length) (tapAt w.length)=false ∧
    movie w b (pick w.length+1) (tapAt w.length+1)=Parity.bit w b ∧
    movie w b (contact w.length) (hub w.length+31)=Parity.bit w b := by
  rw [←(geometry w b).1,←(geometry w b).2,
    show point w b (pick w.length) (Frontier.pin w b)+1=point w b (pick w.length+1) (Frontier.pin w b)
      by unfold point;omega,observe,observe,observe,Ruler.add]
  exact ⟨(raw ..).1,(raw ..).2,atSocket ..⟩

theorem atHub : Coupler.Panel (movie w b (contact w.length)) (hub w.length) := by
  have a := panel w b
  constructor
  · intro i
    rw [movie,start,Copper.translate,
      show shift w b+(hub w.length-↑i)=station w b-↑i by unfold shift;omega]
    exact a.1 _
  intro i l
  rw [movie,start,Copper.translate,
    show shift w b+(hub w.length+1+↑i)=station w b+1+↑i by unfold shift;omega]
  exact a.2 _ l

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Strike
