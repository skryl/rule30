import Rule30.WatchHeadSlotsState

/-!
The row is a phase of the pulse train with a 46-tick hidden suffix.
All temporary changes in every lower cell are included in the invariant.
The stored adjustment in the high suffix is never used to steer the scan.
-/
namespace Rule30.HeadSlots
open HeadContact (Train)
open HeadEquity (marks cross)
open HeadRates (shift)
open Quad.Hidden (bank)
open Ruler (frame same add)

def base (n : Nat) : Row := fun i =>
  if i<33 then false else bank (marks n) i

theorem high (n : Nat) : ∀ i≥33,base n i=bank (marks n) i := by
  intro i hi
  rw [base,if_neg (by omega)]

theorem begins (n : Nat) : base n 33=true := by
  rw [high n _ (by decide),bank,show marks n (33/372)=true by simp [marks]]
  rfl

def train (n : Nat) : Train where
  seed := base n
  site := 33
  period := 46
  active := by decide
  start := ⟨begins n,fun i h => by rw [base,if_pos h]⟩
  ready := by
    intro i hi
    rw [same (high n) 46 i hi,Quad.Hidden.reset,high n i hi]

def input (a b h : Nat) := origin a (price (start a b h).slots)
def seed (a b h : Nat) := (train (input a b h)).phase (start a b h).phase
def bottom (s : State) : Int := 33-92*↑s.phase

structure Engine (x : Row) (r n : Nat) (s : State) : Prop where
  valid : s.Valid n
  exactRow : shift x r=(train n).phase s.phase

variable {x : Row} {r n : Nat} {s : State}

theorem initial (a b h : Nat) (e : b≤a) :
    let s := start a b h
    let n := input a b h
    Engine (seed a b h) 0 n s ∧ s.u n=a ∧ s.v n=b ∧
      ∀ i,s.slots.testBit (s.gap+1+i)=h.testBit i := by
  obtain ⟨z,g,k,l⟩ := State.initial a b h e
  exact ⟨⟨z,by funext i;rw [shift,Int.natCast_zero,Int.add_zero];rfl⟩,g,k,l⟩

theorem Engine.step (h : Engine x r n s) :
    Engine (run x s.ticks) (r+s.ticks) n s.next := by
  refine ⟨h.valid.advance,?_⟩
  rw [h.valid.clock,Train.phase_add,←h.exactRow,cross,Int.natCast_add]
  rfl

theorem Engine.run (h : Engine x r n s) (k : Nat) :
    Engine (Rule30.run x (s.elapsed k)) (r+s.elapsed k) n (s.visit k) := by
  induction k with
  | zero => simpa [State.visit,State.elapsed,Rule30.run] using h
  | succ k ih =>
    rw [State.visit,State.elapsed,run_add,←Nat.add_assoc]
    exact ih.step

theorem Engine.high (h : Engine x r n s) (i : Int) (hi : 33≤i) :
    x (i+↑r)=bank (marks n) i := by
  change shift x r i=_
  rw [h.exactRow,(train n).reset _ i hi]
  exact HeadSlots.high n i hi

theorem Engine.low (h : Engine x r n s) : Center.Edge x (bottom s+↑r) := by
  have g := (train n).start.after ((train n).period*s.phase)
  change Center.Edge (Rule30.run _ (46*s.phase)) (33-↑(46*s.phase:Nat)) at g
  have e (j : Int) : x (j+↑r)=Rule30.run (train n).seed (46*s.phase) (j+↑(46*s.phase:Nat)) :=
    congrFun h.exactRow j
  constructor
  · rw [e,show bottom s+↑(46*s.phase:Nat)=33-↑(46*s.phase:Nat) by unfold bottom;omega]
    exact g.1
  intro i hi
  rw [←Int.sub_add_cancel i (r:Int),e]
  exact g.2 _ (by unfold bottom at hi;omega)

theorem exteriors (a b h : Nat) (e : b≤a) (i : Int) :
    let n := input a b h
    (i<bottom (start a b h) → seed a b h i=false) ∧
    (372*(↑n+4)≤i → seed a b h i=bank Quad.Hidden.blank i) := by
  have g := (initial a b h e).1
  let n := input a b h
  constructor
  · intro hi
    exact g.low.2 i (by omega)
  intro hi
  have z : ∀ j,j<0 ∨ ↑(n+4:Nat)≤j → marks n j=false := by
    intro j hj
    rw [marks,decide_eq_false_iff_not];omega
  have k := g.high i (by omega)
  rw [Int.natCast_zero,Int.add_zero] at k
  exact k.trans (Quad.Hidden.finite z i (by omega))

end Rule30.HeadSlots
