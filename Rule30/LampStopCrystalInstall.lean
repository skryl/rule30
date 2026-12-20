import Rule30.LampStopCrystalQuiet
import Rule30.LampStopEchoInstall
import Rule30.BobbinLogicTailBoundaryPulsePostRuntime
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalPeriod
import Rule30.Locality

/-!
The crystal entry and stock can replace every ray west of the
Echo port. The original finite or infinite signal reaches the
new receiver unchanged. Every count and the infinite branch
share one port and the same 656- and 20-cell exteriors.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Crystal.Watch
open Fifteen Branch Pick Short Twin Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Grid.Revisit.Visit
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (Shows trit)
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet
open Three (western)
variable {x y : Row} {n i k j t m : Nat} {b : Bool} {r a : Int}


def mount (x : Row) (n : Nat) : Row :=
  fun j=>if j≤ -↑n then load stock (-j-↑n).toNat else x j

theorem right (x : Row) (n : Nat) (r : Int) (l : -↑n<r) :
    mount x n r=x r := if_neg (by omega)

theorem left (x : Row) (n : Nat) : drop (Three.western (mount x n)) n=load stock := by
  funext j
  rw [drop,Three.western,mount,if_pos (by omega),
    show (- -↑(n+j:Nat)-↑n:Int).toNat=j by omega]

theorem same {u : Trace} (h : Shows x n u) : Shows (mount x n) n u := by
  intro t l
  have e (i : Int) (p : -↑n<i) : frame (mount x n) t i=frame x t i :=
    Rule30.light_cone (fun j d _=>right _ _ _ (by omega))
  rw [←h t l,Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
    e _ (by omega),e _ (by omega)]

theorem idle (k : Nat) : Shows Lane.Echo.Post.forever 36 (stack k).reverse := by
  have g : Shows Lane.Echo.Post.forever 36 (stack 7).reverse :=
    (Lane.Echo.Post.Probe.ready 0).1
  rw [show 7=6+1 by rfl,stack,append_train,List.reverse_append] at g
  have f := take g
  induction k with
  | zero => intro t l;rw [List.length_reverse,stack,train_size] at l;omega
  | succ k ih =>
    rw [stack,append_train,List.reverse_append]
    intro t l
    by_cases q : t<12
    · rw [List.getElem_append_left (by rw [List.length_reverse,train_size];omega)]
      exact f _ _
    have z : (Twin.train history [] 1).reverse.length=12 := by rfl
    rw [List.getElem_append_right (by omega)]
    simp only [z]
    rw [List.length_append,z] at l
    have a := ih (t-12) (by unfold stack;omega)
    rw [←show Quad.Pulse.Beat.Toggle.trit Lane.Echo.Post.forever 36 (t-12)=(Twin.train history [] k).reverse[t-12]'(by omega) from a,Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
      ←Lane.Echo.Post.clock (t-12),show t-12+12=t by omega]

def board (m : Option Nat) := mount (Lane.Echo.Stop.row m) 36

theorem installed (i : Nat) (b : Bool) :
    Armed (board (some (4*i+b.toNat))) 36 i b :=
  ⟨by decide,same (Lane.Echo.Stop.installed _).2.1,left _ _⟩

theorem supplied : Dormant (board none) 36 :=
  ⟨by decide,fun k=>same (idle k),left _ _⟩

theorem east (m : Option Nat) (p : Int) (l : ↑(Lane.Echo.Stop.limit m)<p) :
    board m p=Three.wind 4 p :=
  (right _ 36 _ (by omega)).trans (Lane.Echo.Stop.east m p l)

theorem west (m : Option Nat) (k : Nat) :
    board m (-↑(753+k:Nat))=stock (164+k) := by
  have h := congrFun (Crystal.tail) k
  have g := congrFun (left (Lane.Echo.Stop.row m) 36) (717+k)
  rw [drop,Three.western,show 36+(717+k)=753+k by omega] at g
  exact g.trans h

end Field.Crystal.Watch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
