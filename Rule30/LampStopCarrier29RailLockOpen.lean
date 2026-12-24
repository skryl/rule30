import Rule30.LampStopCarrier29RailLockChain

/-! An open strip can be installed to the west of any occurrence of the starting signal. -/
namespace Rule30.LampStop.Carrier29.RailLock
set_option Elab.async false

open Ruler (frame)

def free : Nat → Nat → Face → Bool
  | 0,_,_ => true
  | d+1,z,s => wraps s && free d (z >>> 1) (next s (z.testBit 0))

variable {x : Row} {i : Int} {s : Face} {d z : Nat}

theorem Seen.opening (q : Seen x i s) (e : wraps s=true) : Cyclic x (i-1) := by
  intro t
  induction t with
  | zero =>
    rw [Nat.zero_add,q.predicts (by decide),Ruler.origin]
    exact (close s _).mp e
  | succ t ih =>
    rw [show t+1+58=t+58+1 by omega,update x i (t+58),update x i t,ih,q.shows,q.shows,
      Nat.add_mod_right]

theorem Word.drop (h : Word x i (d+1) z) : Word x (i-1) d (z >>> 1) := by
  intro j l
  rw [Nat.testBit_shiftRight,show i-1-1-↑j=i-1-↑(1+j:Nat) by omega]
  exact h _ (by omega)

theorem install (a : free d z s=true) (q : Seen x i s) (h : Word x i d z) :
    Strip x i d := by
  induction d generalizing i z s with
  | zero => exact fun _ l => by omega
  | succ d ih =>
    rw [free,Bool.and_eq_true] at a
    have c := q.opening a.1
    have y := q.output c
    have f : x (i-1)=z.testBit 0 := by simpa using h 0 (by omega)
    rw [f] at y
    have r := ih a.2 y h.drop
    intro j l
    cases j with
    | zero => simpa using c
    | succ j =>
      rw [show i-1-↑(j+1:Nat)=i-1-1-↑j by omega]
      exact r _ (by omega)

def west (x : Row) (i : Int) (z : Nat) : Row := fun j =>
  if j<i then z.testBit (i-1-j).toNat else x j

theorem westWord (x : Row) (i : Int) (z d : Nat) : Word (west x i z) i d z := by
  intro j _
  rw [west,if_pos (by omega),show (i-1-(i-1-↑j)).toNat=j by omega]

theorem Seen.west (q : Seen x i s) (z : Nat) : Seen (RailLock.west x i z) i s := by
  refine ⟨q.bound,?_⟩
  have f : ∀j≥i,RailLock.west x i z j=x j := fun j h => if_neg (by omega)
  intro t
  rw [←q.shows,port,port,Ruler.same f _ _ (by omega),Ruler.same f _ _ (by omega)]

def alternative : Nat :=
  0x20438494a0fabd81f15499fb926f9e1dcd491c850fc689c8ed6095acff7e577ec7fcdfee1656512161b827244a015cd27035e8819a3d951615a695ba2973f29ca1745f30fbc1b3651fb1cf440d987bc9d6fff906b2a7f2453c4ed952f06da9533ad923df18154df0be806948d7b75

set_option maxRecDepth 48000 in
set_option maxHeartbeats 300000000 in
theorem enough : free 883 alternative first=true := by decide +kernel

theorem sharp (q : Seen x i first) :
    ∃y : Row,(∀j≥i,y j=x j) ∧ Seen y i first ∧ Strip y i 883 ∧ ¬Word y i 293 rail := by
  have f := q.west alternative
  have b := westWord x i alternative 883
  refine ⟨_,fun j l => if_neg (by omega),f,install enough f b,?_⟩
  intro z
  have e := (b 131 (by decide)).symm.trans (z 131 (by decide))
  exact (by decide : alternative.testBit 131≠rail.testBit 131) e

end Rule30.LampStop.Carrier29.RailLock
