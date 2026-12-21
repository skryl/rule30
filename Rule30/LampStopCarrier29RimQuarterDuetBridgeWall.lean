import Rule30.LampStopCarrier29RimQuarterDuetBridgeLoop
import Rule30.LampStopCarrier29RimQuarterDuetDock

/-! Fixed absolute exteriors even for unbounded initial counts. Holding one
startup time fixed makes extra blocks of 203 neutral counter slots contribute
exactly 3,416 clock periods. Each block also preserves the eastern phase. -/
namespace Rule30.LampStop.Carrier29.Rim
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
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge
open Rearm (Machine West)
namespace Wall

def boot (L : Nat) := 6+488*L
def supplyAt (L : Nat) (s : RingScan.Tape) :=
  Rearm.preload (Rearm.carrier (23+5*L) (boot L)) s

/-- The launch cut is always ray 2. All varying slots are to its east. -/
def startFrom (L : Nat) (s : RingScan.Tape) (v : List Bool) : Row := fun i =>
  if i≤ -2 then supplyAt L s (-i-2).toNat
  else Carrier29.board true v (i-↑(715*v.length:Nat))

def start (L : Nat) (a : Bank) := startFrom L (stock a)

theorem translate (x : Row) (n t : Nat) :
    trit (Sensor.translate x (-↑n)) 2 t=trit x (2+n) t := by
  rw [Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
    Ruler.frame,Ruler.frame,Sensor.move,Sensor.move]
  congr 2 <;> omega

theorem initial {x : Row} {n p t : Nat} (h : Arrival x (2+n) p t) :
    Arrival (Sensor.translate x (-↑n)) 2 p t := by
  refine ⟨h.aligned,fun i l => (translate _ _ _).trans (h.prior i l),?_⟩
  intro i l
  have v := translate x n (t+i)
  rw [Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,Ruler.add,Ruler.add] at v
  exact v.trans (h.active i l)

theorem launchFrom {L j : Nat} (s : RingScan.Tape) (v : List Bool)
    (len : v.length=L+203*j) :
    Machine (frame (startFrom L s v) (boot L)) 2 (3416*j+v.count true) s := by
  have w := (Carrier29.visit v []).1
  rw [List.append_nil,Carrier29.port,Carrier29.date,Carrier29.cost,
    show 6+(488*v.length+29*v.count true)=boot L+29*(3416*j+v.count true) by
      unfold boot;omega] at w
  have g : Arrival (startFrom L s v) 2 (Carrier29.offset v)
      (boot L+29*(3416*j+v.count true)) := by
    apply Meter.same (initial w)
    intro i l
    rw [startFrom,if_neg (by omega),Sensor.translate,Int.sub_eq_add_neg]
  apply Rearm.common (by decide) g
  have z : Rearm.carrier (Carrier29.offset v) (boot L)=Rearm.carrier (23+5*L) (boot L) := by
    unfold Rearm.carrier
    congr 1
    funext i
    exact clock_congr (by unfold Carrier29.offset;omega)
  rw [z]
  funext i
  change startFrom L s v (-↑(2+i:Nat))=_
  rw [startFrom,if_pos (by omega),show (-(-↑(2+i:Nat))-2:Int).toNat=i by omega]
  rfl

theorem launch {L j : Nat} (a : Bank) (v : List Bool)
    (len : v.length=L+203*j) :
    Machine (frame (start L a v) (boot L)) 2 (3416*j+v.count true) (stock a) :=
  launchFrom _ _ len

theorem shared (L : Nat) (a : Bank) (v w : List Bool) (i : Int) (l : i≤ -2) :
    start L a v i=start L a w i := by
  rw [start,startFrom,startFrom,if_pos l,if_pos l]

def eastern (L : Nat) : Row := fun i =>
  Carrier29.east 0 ((i-↑(715*L:Nat)+1)%35).toNat

theorem rightPeriod (L : Nat) (i : Int) : eastern L (i+35)=eastern L i := by
  rw [eastern,eastern,
    show (i+35-↑(715*L:Nat)+1)%35=(i-↑(715*L:Nat)+1)%35 by omega]

theorem rightFrom {L j : Nat} (s : RingScan.Tape) (v : List Bool) (len : v.length=L+203*j)
    (i : Int) (l : 19+↑(715*v.length:Nat)≤i) : startFrom L s v i=eastern L i := by
  rw [startFrom,if_neg (by omega),Carrier29.board,if_pos (by omega),Carrier29.tip,
    if_neg (by omega),eastern,Carrier29.east,Carrier29.east]
  rw [show (i-↑(715*v.length:Nat)+1).toNat%35=((i-↑(715*L:Nat)+1)%35).toNat%35 by omega]

theorem right {L j : Nat} (a : Bank) (v : List Bool) (len : v.length=L+203*j)
    (i : Int) (l : 19+↑(715*v.length:Nat)≤i) : start L a v i=eastern L i :=
  rightFrom _ _ len _ l

theorem left {L j r : Nat} (a : Bank) (v : List Bool) (len : v.length=L+203*j)
    (l : 3416*j+v.count true=code false r) :
    ∃b p : Nat,0<p ∧ b+p≤2^(2*(boot L+elapsed false a)) ∧
      ∀w : List Bool,∀i≤ -↑(2+span a:Nat)-(b:Int),
        start L a w (i-p)=start L a w i := by
  have f := launch a v len
  rw [l] at f
  obtain ⟨b,p,pos,u,e⟩ := tail f
  exact ⟨b,p,pos,u,fun w i h => (shared L a w v (i-p) (by omega)).trans
    ((e i h).trans (shared L a v w i (by omega)))⟩

/-- Any unary count r. Only slot lengths and bits encode r. -/
def blocks (r : Nat) := (16*r)/3416
def operand (r : Nat) :=
  List.replicate (16*r%3416+1) true ++
  List.replicate (3409+203*blocks r-(16*r%3416+1)) false

theorem length (r : Nat) : (operand r).length=3409+203*blocks r := by
  simp only [operand,List.length_append,List.length_replicate]
  omega

theorem count (r : Nat) : 3416*blocks r+(operand r).count true=code false r := by
  simp [operand,blocks,List.count_append,List.count_replicate,code]
  omega

def board (a : Bank) (r : Nat) := start 3409 a (operand r)

theorem seeded (a : Bank) (r : Nat) :
    Machine (frame (board a r) (boot 3409)) 2 (code false r) (supply false a) := by
  rw [enter,←count]
  exact launch a _ (length r)

theorem backgrounds (a : Bank) :
    ∃l : Int,∃p : Nat,0<p ∧ ∀r,
      (∀i≤l,board a r i=board a 0 i ∧ board a r (i-p)=board a r i) ∧
      ∀i : Int,19+↑(715*(operand r).length:Nat)≤i → board a r i=eastern 3409 i := by
  obtain ⟨b,p,h,_,e⟩ := left a _ (length 0) (count 0)
  exact ⟨-↑(2+span a:Nat)-↑b,p,h,fun r =>
    ⟨fun i z => ⟨shared _ _ _ _ _ (by omega),e _ i z⟩,right a _ (length r)⟩⟩

/-- A much smaller launch for the unbounded subfamily 427j. It uses
406j passive slots and one live slot. Boot lasts just 494 ticks. -/
def brief (j : Nat) := true :: List.replicate (406*j) false

theorem short (a : Bank) (j : Nat) :
    Machine (frame (start 1 a (brief j)) 494) 2 (code false (427*j)) (supply false a) := by
  have f := launch (L:=1) (j:=2*j) a (brief j) (by simp [brief];omega)
  rw [show 3416*(2*j)+(brief j).count true=code false (427*j) by
    simp [brief,List.count_cons,List.count_replicate,code];omega] at f
  rw [enter]
  exact f

end Wall
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
