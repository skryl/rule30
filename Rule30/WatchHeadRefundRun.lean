import Rule30.WatchHeadRefundTurn

/-!
Input b is the smaller initial amount. The larger one starts at
b plus the fee of address d. The payload h gives arbitrary independent
occupancy above d. The two exterior words are fixed across all inputs.
-/
namespace Rule30.HeadRefund
open HeadSlots (State train origin plus minus free room read)
open HeadRates (shift)
open HeadEquity (cross)
open Quad.Hidden (bank blank)

def start (d h : Nat) : State := ⟨2^(d+1)*(h+1)-1,d⟩
def tag (b d h : Nat) := 2*origin (b+fee d) (wallet (start d h).slots)
def seed (b d h : Nat) := (train (tag b d h)).phase (start d h).phase

def decode (x : Row) (k : Nat) :=
  let s := read x k
  let n := HeadEquity.origin x k
  (u n s,v n s,s.slots)

def visit (s : State) : Nat → State
  | 0 => s
  | k+1 => turn (visit s k)

structure Machine (x : Row) (r n : Nat) (s : State) : Prop where
  valid : Valid n s
  row : HeadSlots.Engine x r n s

variable {x : Row} {r n k : Nat} {s : State}

theorem initial (b d h : Nat) :
    let s := start d h
    let n := tag b d h
    Machine (seed b d h) 0 n s ∧ u n s=b+fee d ∧ v n s=b ∧
      ∀ i,s.slots.testBit (d+1+i)=h.testBit i := by
  let s := start d h
  let n := tag b d h
  have e : n%2=0 := by unfold n tag;omega
  have p := Nat.mul_pos (Nat.two_pow_pos (d+1)) (show 0<h+1 by omega)
  have l : s.slots+1=2^(d+1)*(h+1) := by simp only [s,start];omega
  have a : s.Valid n := ready e l
  have f := HeadSlots.offset (b+fee d) (wallet s.slots)
  have w : n/2=origin (b+fee d) (wallet s.slots) := by unfold n tag s;omega
  have z : s.gap=d := rfl
  have g : Valid n s := ⟨e,a,by rw [w,z];omega⟩
  have q : u n s=b+fee d := by rw [u,w];omega
  refine ⟨⟨g,a,?_⟩,q,?_,?_⟩
  · funext i
    rw [shift,Int.natCast_zero,Int.add_zero]
    rfl
  · change v n s=b
    rw [v,q,z];omega
  intro i
  have t := Nat.two_pow_pos (d+1)
  rw [Nat.mul_succ] at l
  change s.slots.testBit (d+1+i)=_
  rw [show s.slots=2^(d+1)*h+(2^(d+1)-1) by omega,
    Nat.testBit_two_pow_mul_add h (by omega) (d+1+i),if_neg (by omega),
    show d+1+i-(d+1)=i by omega]

theorem exteriors (b d h : Nat) (i : Int) :
    let n := tag b d h
    (i<HeadSlots.bottom (start d h) → seed b d h i=false) ∧
    (372*(↑n+4)≤i → seed b d h i=bank blank i) := by
  have g := (initial b d h).1.row
  constructor
  · intro hi
    exact g.low.2 i (by omega)
  intro hi
  have a := g.high i (by omega)
  rw [Int.natCast_zero,Int.add_zero] at a
  have z : ∀ j,j<0 ∨ ↑(tag b d h+4:Nat)≤j → HeadEquity.marks (tag b d h) j=false := by
    intro j hj
    rw [HeadEquity.marks,decide_eq_false_iff_not];omega
  exact a.trans (Quad.Hidden.finite z i (by omega))

theorem Machine.step (h : Machine x r n s) :
    Machine (run x 46) (r+46) n (turn s) := by
  refine ⟨h.valid.advance,h.valid.advance.state,?_⟩
  rw [h.valid.clock,HeadSlots.one,←h.row.exactRow,cross,Int.natCast_add]

theorem Machine.forever (h : Machine x r n s) (i : Nat) :
    Machine (run x (46*i)) (r+46*i) n (visit s i) := by
  induction i with
  | zero => simpa [visit,run] using h
  | succ i ih =>
    rw [visit,Nat.mul_succ,run_add,←Nat.add_assoc]
    exact ih.step

theorem Machine.lap (h : Machine x r n s) (e : s.gap=0) (m : Nat) :
    Machine (run x (92*m)) (r+92*m) n ⟨s.slots+2*m,0⟩ := by
  induction m with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero,run,←e]
    exact h
  | succ m ih =>
    have g := ih.step.step
    rw [ih.valid.two rfl,←run_add,←run_add] at g
    rw [Nat.mul_succ,Nat.mul_succ]
    simpa only [Nat.add_assoc,show 46+46=92 by decide] using g

theorem Machine.parsed (h : Machine x r n s) (a : room r n s k) :
    decode x k=(u n s,v n s,s.slots) := by
  rw [decode,(h.row.parsed a).1,(h.row.marks a).2]

theorem Machine.space (h : Machine x r n s) (a : room r n s k) :
    room (r+46) n (turn s) (k+46) := by
  rw [room,h.valid.clock]
  unfold room at a
  omega

end Rule30.HeadRefund
