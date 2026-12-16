import Rule30.TagRelayApexClimb

/-! Produce the sixteen pulses in 662 ticks with arbitrary eastern
material immediately beyond the original register. The launch key
and the whole preceding western continuation are common. -/
namespace Rule30.TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home (cold zeros preserved)
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code span)
open HiddenTile.Ivy.Bud (Stored)
open Plan.Packed (join)
open Rule30.Packet (Has evolve)
open Stride (elapsed checkSteps parse sound)
open Fir (view)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 100000000

def key := 0x4da5266
def boundary (t : Nat) := 0xccccdb00ce6 >>> (2*t)
def feed (y : Row) : Row := fun j =>
  if j< -27 then Restart.under boundary (-5) 22 (view y 5) j
  else key.testBit (j+27).toNat
def load (y : Row) := feed (cold y)
def start (x : Row) := view (run x 662) (-645)

private def course (i : Nibble) := parse ["33333331","33133333","33333331","33333313","33333331","33333331","33333331","13333333","33333313","33333133","33333133","33333331","33313333","33333331","33333331","33333331"][i.val]!

private theorem fitKey (i : Nibble) :
    27≤span i ∧ elapsed (course i)=22 ∧
    checkSteps (middle i) (breadth i) (27+span i) (join 1 27 key (code i)) (course i)=true ∧
    ∀ t : Fin 22, Packet.agree 2 (evolve (join 1 27 key (code i)) t.val) (boundary t.val)=true := by
  decide +revert +kernel

theorem computed (i : Nibble) :
    pulse i=evolve (evolve ((code i <<< 27) ||| key) 22 <<< 1280) 640 % 2^400 := by
  decide +revert +kernel

variable {i : Nibble} {x y : Row}

theorem stage (g : Ready x (feed y) i) :
    Stored (view (run x 22) (-5)) y (breadth i) (middle i) := by
  have p : Has x (-27) 27 key := by
    intro k h
    rw [g.base _ (by omega),feed,if_neg (by omega)]
    congr 1;omega
  have q : Has x (-27+↑(27:Nat)) (span i) (code i) := by simpa using g.word
  have w := p.append q
  obtain ⟨a,b,c,d⟩ := fitKey i
  have f := sound w c
  rw [b] at f
  have lower := Restart.realized (x:=x) (t:=0) (d:=22) (j:= -5)
    (c:=boundary) (y:=view y 5) (by
      intro j l
      rw [run,g.base _ (by omega),feed,if_pos (by omega)]) (by
      intro t l r h
      have z := (w.after (m:=2) t (by omega)).replace (Nat.le_refl _) (d ⟨t,l⟩)
      rw [Nat.zero_add,Ruler.frame,z r h]
      congr 1;omega)
  constructor
  · intro j h
    rw [view,←Nat.zero_add 22,lower _ (by omega),view]
    congr 1;omega
  intro r h
  rw [f _ h,view]
  congr 1;omega

theorem launch (g : Ready x (load y) i) :
    LeftEq (start x) y ∧ Strip (start x) 0 400 (pulse i) := by
  have h : view (run (view (run x 22) (-5)) 640) (-640)=start x := by
    funext k
    rw [Fir.view_run,←run_add,start,view,view,view]
    congr 1 <;> omega
  exact h ▸ climb (stage (y:=cold y) g)

end Rule30.TagRelay.Apex
