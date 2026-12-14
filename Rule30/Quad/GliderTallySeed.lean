import Rule30.Quad.GliderTallyProgram

/-! An effective finite patch, a blank right background and a fixed
period-10096 left background. The latter alternates a probe yielding
zero and a probe yielding one. Each pair adds one unit to the delay. -/
namespace Rule30.Quad.Glider.Tally
open Ruler Packet

def road (s : Stream) (r : Nat) (k : Int) :=
  let i := (-1-k).toNat/2524
  (tile (s i) r).testBit (k-slot 0 i).toNat

def fill (i : Nat) : Op := .sense false (i%2==0)
def program (w : List Op) (i : Nat) : Op := if h:i<w.length then w[i] else fill i
def left := road (deck fill) 0

def seed (w : List Op) : Row := fun k =>
  if k<0 then road (deck (program w)) 0 k
  else if k<38 then (head false).testBit k.toNat else false

variable {x : Row} {s : Stream} {r : Nat} {j : Int}

theorem Bank.of_road (h : ∀ k<j,x k=road s r (k-j)) : Bank x j r s := by
  intro i a ha
  rw [h _ (by unfold slot;omega),road,
    show (-1-(slot j i+↑a-j)).toNat/2524=i by unfold slot;omega]
  rw [show (slot j i+↑a-j-slot 0 i).toNat=a by unfold slot;omega]

theorem Bank.read (h : Bank x j r s) (k : Int) (hk : k<j) : x k=road s r (k-j) := by
  let i := (-1-(k-j)).toNat/2524
  have a : (k-j-slot 0 i).toNat<2524 := by unfold slot i;omega
  have y := h i _ a
  rw [show slot j i+↑(k-j-slot 0 i).toNat=k by unfold slot i;omega] at y
  exact y.symm

theorem initial (w : List Op) : Machine (seed w) 0 false (deck (program w)) := by
  constructor
  · intro i hi
    change i<38 at hi
    rw [seed,if_neg (by omega),if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]
  apply Bank.of_road
  intro i hi
  rw [seed,if_pos hi,Int.sub_zero]
  rfl

theorem left_period (j : Int) (h : j<0) : left (j-10096)=left j := by
  let i := (-1-j).toNat/2524
  have step : (-1-(j-10096)).toNat/2524=i+4 := by unfold i;omega
  rw [left,road,road,step,show deck fill (i+4)=deck fill i by
    unfold deck fill
    rw [show (i+4)%2=i%2 by omega,show (i+4)/2%2=i/2%2 by omega]]
  rw [show j-10096-slot 0 (i+4)=j-slot 0 i by unfold slot;omega]

theorem tails (w : List Op) (j : Int) :
    (j< -5048*↑w.length → seed w j=left j) ∧ (38≤j → seed w j=false) := by
  constructor
  · intro hi
    let i := (-1-j).toNat/2524
    have e : program w (i/2)=fill (i/2) := by rw [program,dif_neg (by unfold i;omega)]
    rw [seed,if_pos (by omega),left,road,road,deck,deck,e]
  intro hi
  rw [seed,if_neg (by omega),if_neg (by omega)]

theorem two (w : List Op) (i : Nat) (e : w.length≤i) :
    (program w i).change+(program w (i+1)).change=1 := by
  rw [program,dif_neg (by omega),program,dif_neg (by omega),fill,fill]
  by_cases h : i%2=0
  · rw [h,show (i+1)%2=1 by omega];decide
  rw [show i%2=1 by omega,show (i+1)%2=0 by omega];decide

theorem growth (w : List Op) (i : Nat) :
    count (program w) (w.length+2*i)=count (program w) w.length+↑i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show w.length+2*(i+1)=w.length+2*i+1+1 by omega,count,count,ih,
      Int.add_assoc,two w _ (by omega)]
    omega

/-- A single seed admits arbitrarily many repeated tests of the same
two cells at a later instruction, terminating with the opposite choice. -/
theorem unbounded (w : List Op) (m : Nat) :
    ∃ i n b, w.length≤i ∧ m≤n ∧ count (program w) i=↑n ∧
      ∀ k≤n,Visit (frame (seed w) (3864*i+46*k)) (0-5048*↑i) false b (k==n) := by
  let r := m + (-(count (program w) w.length)).toNat
  let i := w.length+2*r
  let n := (count (program w) i).toNat
  have c : count (program w) i=count (program w) w.length+↑r := growth w r
  have a : count (program w) i=↑n := by unfold n;unfold r at *;omega
  refine ⟨i,n,(i%2==0),by unfold i;omega,by unfold n;unfold r at *;omega,a,?_⟩
  intro k hk
  exact (initial w).visit a (by rw [program,dif_neg (by unfold i;omega)];rfl) hk

end Rule30.Quad.Glider.Tally
