import Rule30.DoubleTapeDispatchCounter

/-! A single cell beside the stationary tag selects both recurring
registers. After the intervention, the entire controller reappears
with the new branch and a phase independent of the old one. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
open Ruler
open Rule30.Two.Feedback
open Rule30.Plan.Packed (ones ones_bit)
set_option Elab.async false

def Dock (y : Row) (j : Int) (q p : Bool) :=
  Tail y j ∧ Fits y j 305 (packet q p)

def flip (y : Row) (j : Int) := Direction.Cascade.force y j (!y j)

variable {x y : Row} {j : Int} {q p : Bool} {k t : Nat}

theorem Dock.world (h : Dock (frame x t) j q p) : Dock (run x t) (j+t) q p := by
  have e : shift (frame x t) (-t)=run x t := by
    funext i
    rw [shift,frame,show i+ -↑t+t=i by omega]
  rw [←e,show j+t=j- -↑t by omega]
  exact ⟨shiftTail h.1 _,shiftFits h.2 _⟩

theorem Dock.later (h : Dock y j q p) (n : Nat) :
    Dock (run y (8*n)) (j-8*n) q (cycle p n) := by
  have a : Dock (frame y (8*n)) (edge j n) q (cycle p n) :=
    ⟨(h.1.shift n).1,retain h.1 (by decide) h.2 n⟩
  rw [show j-8*n=edge j n+↑(8*n:Nat) by unfold edge;omega]
  exact a.world

theorem Dock.emit (h : Dock y j q p) : Live (run y 7) (j+7) q p := by
  have a : deck y j 0 q p := by
    simpa only [deck,edge,Nat.mul_zero,Ruler.origin,Int.natCast_zero,
      Int.mul_zero,Int.sub_zero] using h
  have e := a.live
  rw [opening,Nat.mul_zero,Nat.zero_add,show edge j 0=j by unfold edge;omega] at e
  exact e.physical

theorem Dock.command (h : Dock y j q p) : y j=q := by
  have a := h.2 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero,(pattern q p).1] at a
  exact a

private theorem table (q p : Bool) :
    steps (packet q p ^^^ 1) 56 &&& ones 305=packet (!q) (!q) := by
  decide +revert +kernel

theorem Dock.reset (h : Dock y j q p) :
    Dock (run (flip y j) 448) (j-448) (!q) (!q) := by
  have tail : Tail (flip y j) j := h.1.force _
  have start : Fits (flip y j) j 305 (packet q p ^^^ 1) := by
    intro i lt
    rw [flip,Direction.Cascade.force,Nat.testBit_xor]
    by_cases e : i=0
    · rw [e,Int.natCast_zero,Int.add_zero,if_pos rfl,h.command,(pattern q p).1]
      cases q <;> decide
    rw [if_neg (by omega),h.2 i lt,show (1:Nat)=2^0 by decide,
      Nat.testBit_two_pow,decide_eq_false (Ne.symm e),Bool.xor_false]
  have endPoint : Dock (frame (flip y j) (8*56)) (edge j 56) (!q) (!q) := by
    refine ⟨(tail.shift 56).1,?_⟩
    intro i hi
    rw [←table q p,Nat.testBit_and,ones_bit,decide_eq_true hi,Bool.and_true]
    exact walk tail start 56 i hi
  rw [show j-448=edge j 56+↑(8*56:Nat) by unfold edge;omega]
  exact endPoint.world

theorem Code.dock (c : Code) (s : Five.State) :
    ∃ p, Dock (run (c.row s) (8*c.delay)) 1 (c.result s) p := by
  let k := c.delay-c.duration
  have lo : 608≤k := by
    have h := c.enough
    unfold span at h
    unfold k
    omega
  have launch := (c.prepared s).moved c.delay
  obtain ⟨p,f⟩ := ready (Launch.tail launch) k lo
  rw [launch.2.1,deck,←Ruler.add,show 8*c.duration+8*k=8*c.delay by unfold k at *;omega] at f
  rw [show (1:Int)=edge (output c.duration c.delay) k+↑(8*c.delay:Nat) by
    unfold output edge k at *;omega]
  exact ⟨p,Dock.world f⟩

/-- An opening in physical coordinates, including the identity of
both raw enable and register sites. -/
def Ports (y : Row) (j : Int) (q p : Bool) :=
  Live y (j+7) q p ∧ Feedback y (j+7) q ∧
  y (j+254)=(!q) ∧ y (j+269)=(!q) ∧
  y (j+268)=leftBit q p ∧ (!y (j+281))=rightBit q p

theorem Dock.ports (h : Dock y j q p) (n : Nat) :
    Ports (run y (8*n+7)) (j-8*n) q (cycle p n) := by
  have g := (h.later n).emit
  rw [←run_add] at g
  obtain ⟨a,b,u,v,_⟩ := g.dual.1
  rw [first,show j-8*n+7+261=j-8*n+268 by omega] at a
  rw [second,show j-8*n+7+274=j-8*n+281 by omega] at b
  rw [enableA,show j-8*n+7+247=j-8*n+254 by omega] at u
  rw [enableB,show j-8*n+7+262=j-8*n+269 by omega] at v
  exact ⟨g,g.feedback,u,(Bool.not_not _).symm.trans (congrArg Bool.not v),a,b⟩

def Rerouted (y : Row) (j : Int) (q p : Bool) :=
  let z := flip y j
  y j=q ∧ z j=(!q) ∧ (∀ i≠j, z i=y i) ∧
  run y 1 (j-1)=q ∧ run z 1 (j-1)=(!q) ∧
  (∀ n : Nat, n<16 → ∀ i≥j-8*n+254, run z (8*n+7) i=run y (8*n+7) i) ∧
  ∀ n, Ports (run y (448+(8*n+7))) (j-448-8*n) q (cycle p n) ∧
       Ports (run z (448+(8*n+7))) (j-448-8*n) (!q) (cycle (!q) n)

theorem Dock.reroute (h : Dock y j q p) : Rerouted y j q p := by
  have change : flip y j j=(!q) := by
    rw [flip,Direction.Cascade.force,if_pos rfl,h.command]
  have outside : ∀ i≠j, flip y j i=y i := fun _ hi => if_neg hi
  have after : Tail (flip y j) j := h.1.force _
  have a := h.1.sample 0
  have b := after.sample 0
  rw [station,Int.natCast_zero,Int.mul_zero,Int.sub_zero,h.command] at a
  rw [station,Int.natCast_zero,Int.mul_zero,Int.sub_zero,change] at b
  refine ⟨h.command,change,outside,a,b,?_,?_⟩
  · intro n lo i hi
    apply light_cone
    intro r _ _
    exact outside _ (by omega)
  intro n
  have start := h.later 56
  rw [show cycle p 56=p by cases p <;> decide] at start
  rw [run_add,run_add (flip y j)]
  exact ⟨start.ports n,h.reset.ports n⟩

/-- The last tick of the first tag has the command at physical
site +1. Every eight ticks another such switch is available. -/
theorem Code.reroute (c : Code) (s : Five.State) :
    ∃ t p, First (c.row s) 0 t (c.result s) ∧
      ∀ k, Rerouted (run (c.row s) (t+9+8*k)) (1-8*k) (c.result s) (cycle p k) := by
  obtain ⟨p,h⟩ := c.dock s
  have lo := c.enough
  unfold span at lo
  refine ⟨_,p,(c.answer s).1,?_⟩
  intro k
  rw [show 8*c.delay-9+9=8*c.delay by omega,run_add]
  exact (h.later k).reroute

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
