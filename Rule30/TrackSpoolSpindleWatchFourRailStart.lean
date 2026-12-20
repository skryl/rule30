import Rule30.TrackSpoolSpindleWatchFourRailProgram

/-!
Any finite program, any waiting time, gate sequence, resident and
drive on the exact same pair of far backgrounds. At most eight
identity instructions align the result. A computable translation
of the finite patch aligns the western phase.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail
open Ruler (frame)
set_option maxRecDepth 7500
set_option maxHeartbeats 7000000

def padding (c : Stage) (w : Program) := 4*(c.ticks+12+ticks w)%9
def aligned (c : Stage) (w : Program) := w++List.replicate (padding c w) Instruction.wait
def cycles (c : Stage) (w : Program) := (c.ticks+12+ticks (aligned c w))/9
def dest (c : Stage) (w : Program) : Int := -↑(16*cycles c w:Nat)
def launch (c : Stage) (w : Program) := dest c w+↑(width (aligned c w))
def startAt (c : Stage) (w : Program) := launch c w+18+↑c.width
def rawStock (c : Stage) (w : Program) := adapter::plates (aligned c w)
def seed (c : Stage) (w : Program) (b : Bool) : Row := fun i =>
  let j := startAt c w
  if i<j then c.pack (prepare (rawStock c w)) (j-1-i).toNat
  else if i<j+8 then (letter b).testBit (i-j).toNat else false

theorem waits (u : Nat) (q : State) :
    ticks (List.replicate u Instruction.wait)=2*u ∧ value q (List.replicate u Instruction.wait)=q := by
  induction u with
  | zero => exact ⟨rfl,rfl⟩
  | succ u ih =>
    rw [List.replicate_succ]
    have b : ticks (.wait::List.replicate u Instruction.wait)=
        2+ticks (List.replicate u Instruction.wait) := by simp [ticks,Instruction.cost]
    rw [b,ih.1]
    exact ⟨by omega,ih.2⟩

theorem sync (c : Stage) (w : Program) :
    padding c w<9 ∧ c.ticks+12+ticks (aligned c w)=9*cycles c w := by
  unfold cycles aligned
  rw [(join _ _).1,(waits _ 0).1]
  unfold padding
  omega

theorem alignedValue (c : Stage) (w : Program) (q : State) :
    value q (aligned c w)=value q w := by
  unfold aligned value
  rw [List.foldl_append]
  exact (waits _ _).2

theorem boot (c : Stage) (w : Program) (b : Bool) :
    let z := frame (seed c w b) (c.ticks+12)
    Mounted (seed c w b) (startAt c w) b c ∧
    Port z (launch c w) (input c b) ∧ Loaded z (launch c w) (plates (aligned c w)) := by
  let j := startAt c w
  let x := seed c w b
  have e : X x j b := by
    intro i l
    unfold x seed
    change (if j+↑i<j then _ else if j+↑i<j+8 then (letter b).testBit (j+↑i-j).toNat
      else false)=_
    rw [if_neg (by omega),if_pos (by omega),show (j+↑i-j).toNat=i by omega]
  have g (m : Nat) : Stock x j (c.pack (prepare (rawStock c w))) (c.width+m) := by
    intro i _
    unfold x seed
    change (if j-1-↑i<j then c.pack _ (j-1-(j-1-↑i)).toNat else _)=_
    rw [if_pos (by omega),show (j-1-(j-1-↑i)).toNat=i by omega]
  have h := (mount e (g 0)).1
  have p := h.ready.pair
  have y : Loaded (frame x c.ticks) (c.port j-34) (rawStock c w) := by
    apply installed
    intro i
    exact h.ready.restored (mount e (g (i+1))).2 i (by omega)
  have eq : c.port j-34-18=launch c w := by rw [Stage.atPort];unfold j startAt;omega
  have f (n : Nat) := receive p (show StripPlan.Ready (frame x c.ticks) (c.port j-34)
      (adapter::(plates (aligned c w)++[last n])) from y n)
  rw [eq] at f
  dsimp only
  rw [Ruler.add]
  exact ⟨h,(f 0).1,fun n => (f n).2⟩

theorem answer (c : Stage) (w : Program) (b : Bool) :
    Active (frame (seed c w b) (9*cycles c w)) (dest c w) (value (input c b) w) := by
  obtain ⟨_,p,s⟩ := boot c w b
  have g := finish p s
  rw [←Ruler.add,(sync c w).2,alignedValue,launch,Int.add_sub_cancel] at g
  exact g

theorem background (c : Stage) (w : Program) (b : Bool) :
    Same (seed c w b) (base 0) (dest c w-↑(3024*cycles c w:Nat)) ∧
    (∀i,startAt c w+8≤i → seed c w b i=false) := by
  refine ⟨fixed (answer c w b).2,?_⟩
  intro i l
  simp only [seed,if_neg (show ¬i<startAt c w by omega),if_neg (show ¬i<startAt c w+8 by omega)]

theorem forever (c : Stage) (w : Program) (b : Bool) (n : Nat) :
    Active (frame (seed c w b) (9*cycles c w+18*n)) (dest c w-↑(32*n:Nat))
      (value (input c b) w) := by
  rw [Ruler.add]
  exact (answer c w b).forever n

end Rule30.TrackSpool.Spindle.Watch.Four.Rail
