import Rule30.PentaTollEastStrikeGridFifoBlockLaw

/-! An ultimately periodic controller. Its finite part contains
the initial input after the first bit. Its period is one write
command, one command per prescribed symbol and a terminal test. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Block
open Routing.Op (Pins)
open Two.Feedback.Five (Held)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 650

inductive Instruction where
  | prefixSlot (c : Bit)
  | transfer (a c : Bit) (g : Gate)
  | finalSlot

def stage : Instruction → Row → Row
  | .prefixSlot c => Append.pass c
  | .transfer a c g => load a c g
  | .finalSlot => Reference.load

theorem stagePins (c : Instruction) {x y : Row} {n : Nat} (h : Pins x n y) :
    Pins (stage c x) (524288+n) (stage c y) := by
  cases c with
  | prefixSlot c => exact Append.passPins c h
  | transfer a c g => exact loadPins a c g h
  | finalSlot => exact Reference.loadPins h

def controller : Controller Instruction := ⟨stage,fun c {_ _ _} h => stagePins c h⟩
def schedule (w : List Bool) (g : Gate) : Nat → Instruction
  | 0 => .transfer none w[0]? g
  | i+1 => if i<w.length then .transfer w[i]? w[i+1]? g else .finalSlot
def plan (p w : List Bool) (g : Gate) (k : Nat) : Instruction :=
  if k<p.length then .prefixSlot p[k+1]? else schedule w g (offset p w k)
def supply (p w : List Bool) (g : Gate) := controller.supply (plan p w g)
def install (p w : List Bool) (g : Gate) :=
  controller.install (plan p w g) p.length (span w) (Append.state p 0)

variable {x y : Row} {p w : List Bool} {g : Gate} {k i j : Nat}

theorem repeats (p w : List Bool) (g : Gate) :
    Controller.Repeats (plan p w g) p.length (span w) := by
  refine ⟨by unfold span;omega,?_⟩
  intro k l
  rw [plan,plan,if_neg (by omega),if_neg (by omega),offset,offset,
    show k+span w-p.length=k-p.length+span w by omega,Nat.add_mod_right]

theorem suffix (p : List Bool) (g : Gate) (j : Nat) (l : i<span w) :
    plan p w g (start p w j+i)=schedule w g i := by
  rw [plan,if_neg (by unfold start;omega),(divide p j l).2]

theorem cycle (p w : List Bool) (g : Gate) (k : Nat)
    (h : Held (run x (524288*k)) (stage (plan p w g k) y) (state p w g x k)) :
    Write.Round (run x (524288*k)) y (state p w g x (k+1)) (event p w g x k) := by
  by_cases l : k<p.length
  · rw [plan,if_pos l,stage,state,if_pos l,Append.state,dif_pos l] at h
    rw [(before w g x (show k+1≤p.length by omega)).1,Append.next l,event,if_pos l]
    have d := (Append.preliminary _ _ _ h).1
    exact ⟨d.contact,d.window,d.sparse,by simp,d.next⟩
  obtain ⟨j,i,rfl,u⟩ := decompose w (show p.length≤k by omega)
  have a := current p g x j u
  rw [suffix p g j u,a.1] at h
  rw [a.2.2,Nat.add_assoc]
  cases i with
  | zero =>
    rw [schedule,stage,frame] at h
    rw [(current p g x j (show 1<span w by unfold span;omega)).1,frame,held,pickup,run_add]
    exact beginBlock _ _ _ h
  | succ i =>
    rw [schedule,frame] at h
    by_cases d : i<w.length
    · rw [if_pos d,stage,List.getElem?_eq_getElem d] at h
      rw [(current p g x j (show i+1+1<span w by unfold span;omega)).1,frame,
        ←(valid _ _ _ _ _).1]
      exact shift _ _ _ _ h
    have e : i=w.length := by unfold span at u;omega
    rw [if_neg d,stage,List.getElem?_eq_none (by omega)] at h
    rw [show start p w j+(i+1+1)=start p w (j+1) by rw [forward];unfold span;omega,
      (initial _ _ _ _ _).1,←(valid _ _ _ _ _).1,←(valid _ _ _ _ _).2]
    exact renew _ h

theorem slot (h : Held (run x (524288*k)) (supply p w g k) (state p w g x k)) :
    Write.Round (run x (524288*k)) (supply p w g (k+1))
      (state p w g x (k+1)) (event p w g x k) :=
  cycle p w g k ⟨h.base.trans (controller.assembled (plan p w g) k),h.data⟩

theorem runs (h : Held x (supply p w g 0) (Append.state p 0)) (k : Nat) :
    Held (run x (524288*k)) (supply p w g k) (state p w g x k) := by
  induction k with
  | zero => rw [(before w g x (Nat.zero_le p.length)).1];exact h
  | succ k ih =>
    have a := (slot ih).next
    rw [Nat.mul_succ,run_add]
    exact a

theorem built (p w : List Bool) (g : Gate) (u : List Bool) :
    (install p w g).row u=controller.row (plan p w g) (Append.state p 0) u :=
  controller.built (repeats p w g)
    (fun k => (runs (p:=p) (w:=w) (g:=g) (controller.seed (plan p w g) (Append.state p 0) []) k).base) u

theorem seed (p w : List Bool) (g : Gate) (u : List Bool) :
    Held ((install p w g).row u) (supply p w g 0) (Append.state p 0) := by
  rw [built]
  exact controller.seed _ _ _

theorem east (p w : List Bool) (g : Gate) (u : List Bool) (j : Int) (l : 8≤j) :
    (install p w g).row u j=u[(j-8).toNat]?.getD false := by
  rw [built,Controller.row,if_neg (by omega),if_neg (by omega)]

theorem pin (p w : List Bool) (g : Gate) (u : List Bool) (k : Nat) :
    let x := (install p w g).row u
    run x (524288*k+69556) (-8)=true ↔ queue p w g x k=[] := by
  dsimp only
  rw [run_add,(slot (runs (seed p w g u) k)).contact,empty]

theorem pulse (p w : List Bool) (g : Gate) (u : List Bool) (t : Nat) :
    let x := (install p w g).row u
    Sparse.probe x t ↔ ∃k,t=524288*k+70515 ∧ queue p w g x k=[] := by
  dsimp only
  let x := (install p w g).row u
  have a : Window.Tracks x (event p w g x) := by
    intro k
    rw [run_add]
    exact (slot (runs (seed p w g u) k)).window
  have b : Sparse.Tracks x (event p w g x) := by
    intro k
    rw [run_add]
    exact (slot (runs (seed p w g u) k)).sparse
  rw [Sparse.equivalent b a,Window.equivalent a,Window.allTicks a]
  simp only [empty,x]

theorem exactTimes (p w : List Bool) (g : Gate) (u : List Bool) (t : Nat) :
    let x := (install p w g).row u
    Plate.alarm.fires (run x t) ↔ ∃k,t=524288*k+69537 ∧ queue p w g x k=[] := by
  refine Plate.exactTimes (pulse p w g u) ?_ t
  intro k q
  have e := (empty _ _ _ _ _).mpr q
  have a := slot (runs (seed p w g u) k)
  rw [run_add,run_add]
  exact ⟨a.ready e,a.contact.trans e⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Block
