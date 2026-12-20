import Rule30.BobbinLogicTailBoundaryPulsePostFast
import Rule30.HiddenTileRelayPulse
import Rule30.Simulation

/-! A literal 25-cell horizontal alarm. Twelve Rule 30 steps on this
word change its leftmost ray. The word is therefore forbidden anywhere
the ordinary twelve-tick drive is still intact. Underflow itself writes
the word at the same place for all starting counts. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
set_option Elab.async false

def mark : Nat := 0x16a0a90
def detector : Detector :=
  ⟨-795,List.ofFn (fun j : Fin 25 => mark.testBit j.val),by simp⟩
def fire (j : Nat) := start j+1440

variable {x : Row} {w i t m j : Nat}

theorem decoded (x : Row) :
    detector.fires x ↔ HiddenTile.Strip x (-795) 25 mark := by
  simp only [Detector.fires,detector,List.length_ofFn,List.get_eq_getElem,
    List.getElem_ofFn,HiddenTile.Strip]
  exact ⟨fun f i l => f ⟨i,l⟩,fun f i => f i i.isLt⟩

theorem forbidden (l : frame x 12 (-795)=x (-795)) : ¬detector.fires x := by
  intro a
  have g := (decoded x).mp a
  have v := HiddenTile.Relay.evolve g 12 0 (by decide)
  have r := g 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at r
  rw [Int.natCast_zero,Int.add_zero,l,r] at v
  exact (by decide +kernel : mark.testBit 0≠(HiddenTile.Relay.play mark 12).testBit 0) v

private theorem changed (j : Nat) (l : j<25) :
    change afterTest (25-j)=mark.testBit j := by
  have h : Stable afterTest := by
    rw [afterTest,Reset.setup,fixed stable]
    exact prepend _ stable
  have e : ∀i<26,afterTest i=(0x28f8ba8:Nat).testBit i := by
    intro i g
    have u : ∀q : Fin 26, afterTest q=(0x28f8ba8:Nat).testBit q.val := by decide +kernel
    exact u ⟨i,g⟩
  have y : ∀q : Fin 25,
      (Repeat.manyBits Echo.first.reverse 0x28f8ba8).testBit (25-q.val)=mark.testBit q.val :=
    by decide +kernel
  rw [change,fixed h,fillLocalMany e _ _ (by omega),Repeat.many_ok]
  exact y ⟨j,l⟩

theorem raised (a : At x 36 (14*m)) :
    detector.fires (Rule30.run x (fire m)) := by
  have g := (keep (keep (keep (walk a (Nat.le_refl m))))).stage.2
  rw [Nat.sub_self,Nat.mul_zero,suffix,if_pos rfl] at g
  simp only [←Ruler.add] at g
  rw [show start m+408+408+408+216=fire m by unfold fire;omega] at g
  apply (decoded _).mpr
  intro j l
  have v := congrFun g (25-j)
  rw [drop,western,Ruler.frame,show -↑(36+start m+632+632+632+278+(25-j):Nat)+↑(fire m)=
      -795+(j:Int) by unfold fire;omega] at v
  exact v.trans (changed _ l)

theorem observedBreak (m : Nat) :
    detector.fires (Rule30.run (input m) (fire m)) := raised (boot m)

end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
