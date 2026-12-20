import Rule30.TrackSpoolSpindleWatchPulse

/-!
A stage consists of a high lane, independent gate slots, a final
Hold, and a resident X. An arbitrary next stage may follow to its
west. All lengths, times and addresses are independent of the data.
-/
namespace Rule30.TrackSpool.Spindle.Watch
open Thread (cut folded)
open Ruler (frame)
open HiddenTile (Strip)
open Rule30.Forward (Op)
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

structure Stage where
  resident : Bool
  gates : Nat → Op
  depth : Nat

namespace Stage
def size (c : Stage) := 4*c.depth+3
def cycles (c : Stage) := 13*c.depth+16
def ticks (c : Stage) := time (c.cycles+1)
def pitch (c : Stage) := 549+456*(c.size+1)
def width (c : Stage) := c.pitch+34
def port (c : Stage) (j : Int) := cut (j-549) (c.size+1)
def signal (c : Stage) (b : Bool) := folded b c.gates c.size
def eval (c : Stage) (b : Bool) := turn c.resident c.cycles ^^ c.signal b
def pack (c : Stage) (v : Nat → Bool) (i : Nat) :=
  if i<c.pitch then Thread.strip c.gates c.size [] i
  else if i<c.width then (load c.resident).testBit (c.width-1-i)
  else prepare c.resident c.cycles v (i-c.width)

theorem sync (c : Stage) : span c.size=due c.cycles := by
  unfold span due time cycles size
  omega

theorem atPort (c : Stage) (j : Int) : c.port j-34=j-↑c.width := by
  unfold port cut width pitch
  omega

end Stage

variable {x : Row} {j : Int} {c : Stage} {b : Bool} {v : Nat → Bool} {m : Nat}

structure Mounted (x : Row) (j : Int) (b : Bool) (c : Stage) : Prop where
  sender : Sender x (j-549) b c.gates c.size
  start : Strip x (c.port j-34) 34 (load c.resident)

theorem mount (z : X x j b) (s : Stock x j (c.pack v) (c.width+m)) :
    Mounted x j b c ∧ Stock x (c.port j-34) (prepare c.resident c.cycles v) m := by
  have a (i : Nat) (l : i<c.pitch) : x (j-1-↑i)=Thread.strip c.gates c.size [] i := by
    rw [s _ (by unfold Stage.width;omega),Stage.pack,if_pos l]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro i l
    rw [show j-549+↑i=j-1-↑(548-i:Nat) by omega,a _ (by unfold Stage.pitch;omega),
      Thread.strip,if_pos (by omega),show 548-(548-i)=i by omega]
  · rw [Int.sub_add_cancel]
    exact z
  · intro k l i r
    let u := 549+(455-i+456*k)
    have f : (455-i)/456=0 := Nat.div_eq_of_lt (by omega)
    have p := a u (by unfold u Stage.pitch;omega)
    simp only [Thread.strip,if_neg (show ¬u<549 by unfold u;omega),
      show u-549=455-i+456*k by unfold u;omega,if_pos (show 455-i+456*k<456*(c.size+1) by omega),
      Nat.add_mul_div_left _ _ (by decide : 0<456),f,Nat.zero_add,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show 455-i<456 by omega),show 455-(455-i)=i by omega] at p
    rw [show cut (j-549) (k+1)+↑i=j-1-↑u by unfold cut u;omega]
    exact p.symm
  · intro i l
    rw [Stage.atPort,show j-↑c.width+↑i=j-1-↑(c.width-1-i:Nat) by unfold Stage.width;omega,
      s _ (by unfold Stage.width;omega),Stage.pack,if_neg (by unfold Stage.width;omega),
      if_pos (by unfold Stage.width;omega),
      show c.width-1-(c.width-1-i)=i by unfold Stage.width;omega]
  intro i l
  rw [Stage.atPort,show j-↑c.width-1-↑i=j-1-↑(i+c.width:Nat) by omega,
    s _ (by omega),Stage.pack,if_neg (by unfold Stage.width;omega),if_neg (by omega),
    Nat.add_sub_cancel]

theorem Mounted.ready (h : Mounted x j b c) :
    Ready x (c.port j) c.resident (c.signal b) c.cycles := by
  obtain ⟨_,q,r⟩ := h.sender.run
  rw [Stage.sync] at q r
  exact ⟨h.start,q,r⟩

theorem deliver (z : X x j b) (s : Stock x j (c.pack v) (c.width+m)) :
    let y := frame x c.ticks
    X y (j-↑c.width) (c.eval b) ∧ Stock y (j-↑c.width) v m := by
  obtain ⟨h,g⟩ := mount z s
  rw [←Stage.atPort]
  exact ⟨h.ready.emit,h.ready.restored g⟩

end Rule30.TrackSpool.Spindle.Watch
