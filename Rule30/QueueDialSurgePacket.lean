import Rule30.QueueDialTideResult

/-! A finite certificate for a true contact in an otherwise quiet wall. The certificate determines the leading edge of a westbound wave. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Surge
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base same)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move elapsed)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
set_option maxRecDepth 4096

open ForwardLoom.Bobbin (X Y source)
open ForwardLoom.Bobbin.Fifo (letters children)
open ForwardLoom.Bobbin.Fifo.Depth (tree)
open Copper.Loom (joined)
open Seal (Layout)
open Flare.Mill.Socket (deadline)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "loadXY" => ForwardLoom.Bobbin.Fifo.load
set_option maxHeartbeats 500000

open Flare (back pass)
open Center.Reverse (word)
set_option maxRecDepth 6000

open Tide (Shape Holds Safe next command rank tap gap ray origin)
open Packet (Has evolve agree)

def doubleWall := Flare.pattern + 2^143*Flare.pattern
def pack (p : Int) := doubleWall >>> (p%143).toNat
def seed (p : Int) := pack (p-90) ^^^ 2^90
def width (t d : Nat) := 90-t-d

def sends (p : Int) (t d : Nat) :=
  let w := Rule30.Packet.evolve (seed p) t
  let n := width t d
  decide (t≤45 ∧ d≤23 ∧ (p+39*↑t-↑d)%143=47) &&
    agree n w (pack (p-90+40*↑t)) && decide ((w >>> n)%32=0)

private theorem table : ∀i : Fin 286,doubleWall.testBit i.val=Flare.bit i.val := by
  decide +kernel

theorem packed (p : Int) (i : Nat) (l : i<140) :
    (pack p).testBit i=Flare.bit (p+↑i) := by
  rw [pack,Nat.testBit_shiftRight]
  have h := table ⟨(p%143).toNat+i,by omega⟩
  dsimp only at h
  rw [h]
  exact Flare.same (by omega)

variable {x : Row} {z p : Int} {t d : Nat}

theorem prepared (h : Base x (z+50) (p+50)) :
    Has (Flare.Copy.flip x z) (z-90) 140 (seed p) := by
  intro i l
  rw [seed,Nat.testBit_xor,packed _ _ l,Nat.testBit_two_pow,
      Flare.Copy.flip,h _ (by omega),show p-90+↑i=p+50+(z-90+↑i-(z+50)) by omega]
  split
  · rw [decide_eq_true (by omega),Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

theorem exposed (h : Base x (z+50) (p+50)) (e : sends p t d=true) :
    Flare.Wave (run (Flare.Copy.flip x z) t) (z-↑d) 0 := by
  rw [sends] at e
  simp only [Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨⟨u,v,j⟩,s⟩,c⟩ := e
  have w := (prepared h).after t (m:=width t d+5) (by unfold width;omega)
  have a := w.replace (b:=pack (p-90+40*↑t)) (Nat.le_add_right _ 5) s
  rw [Flare.Wave,show Flare.center (z-↑d) 0=z-↑d by simp [Flare.center]]
  constructor
  · intro i l
    by_cases q : i<z-↑t
    · have b : Base (Flare.Copy.flip x z) z p := by
        intro y f
        rw [Flare.Copy.flip,if_neg (by omega),h _ (by omega)]
        exact Flare.same (by omega)
      rw [Flare.Cut.baseRun b t i q]
      exact Flare.same (by rw [show Flare.phase 0=47 by decide];omega)
    let r := (i-(z-90+↑t)).toNat
    have b := a r (by unfold width r;omega)
    rw [packed _ r (by unfold r;omega),show z-90+↑t+↑r=i by unfold r;omega] at b
    rw [←b]
    exact Flare.same (by rw [show Flare.phase 0=47 by decide];unfold r;omega)
  rw [Flare.Cut.chip w (r:=width t d) (by unfold width;omega) (by omega),c]
  decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Surge
