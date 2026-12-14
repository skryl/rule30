import Rule30.WatchedEncoding

/-!
An eight-tick controller that stays synchronized after every decision.
At the start of each pass the first two cells hold the same bit q.
If q is false then the third cell is also false. The clock keeps this
invariant and updates q by NAND with a bit read from the next three
cells. The rest of the finite word is unrestricted.
-/
namespace Rule30.Quick

open Watched (tick tick_zero tick_next)

def clock (t : Nat) := decide (t%8≠7)

def slot (j : Nat) := if j<8 then j else 8 + (j-8)%7

def trace : Nat → Nat
  | 0 => 127  | 1 => 192 | 2 => 159 | 3 => 16
  | 4 => 151  | 5 => 92  | 6 => 241 | 7 => 5
  | 8 => 119  | 9 => 204 | 10 => 153 | 11 => 17
  | 12 => 17  | 13 => 153 | _ => 85

def wall (t j : Nat) := (trace (slot j)).testBit (t%8)
def state (t x : Nat) : Row := fun i =>
  if i≤0 then wall t (-i).toNat else x.testBit (i-1).toNat
def row := state 0

theorem left (t x : Nat) {i : Int} (h : i≤0) :
    state t x i=wall t (-i).toNat := if_pos h

theorem right (t x i : Nat) :
    state t x (1+↑i)=x.testBit i := by
  rw [state,if_neg (by omega),show ((1:Int)+↑i-1).toNat=i by omega]

theorem center (t x : Nat) : state t x 0=clock t := by
  rw [left _ _ (by decide)]
  exact (show ∀ d : Fin 8, (127:Nat).testBit d.val=decide (d.val≠7) by decide)
    ⟨t%8,by omega⟩

theorem edge (t x : Nat) : state t x 1=x.testBit 0 := right t x 0

private theorem inside (t j : Nat) (hj : 0<j) :
    localRule (wall t (j+1)) (wall t j) (wall t (j-1)) = wall (t+1) j := by
  have e : ∀ k : Fin 16, 0<k.val → ∀ d : Fin 8,
      localRule (wall d.val (k.val+1)) (wall d.val k.val) (wall d.val (k.val-1)) =
        wall (d.val+1) k.val := by decide +kernel
  let k : Nat := if j<9 then j else 9+(j-9)%7
  have a := e ⟨k,by unfold k;split <;> omega⟩
    (by dsimp;unfold k;split <;> omega) ⟨t%8,by omega⟩
  simp only [wall,Nat.mod_mod] at a ⊢
  rw [show slot (k+1)=slot (j+1) by unfold slot k;repeat' first | omega | split,
    show slot k=slot j by unfold slot k;repeat' first | omega | split,
    show slot (k-1)=slot (j-1) by unfold slot k;repeat' first | omega | split,
    show (t%8+1)%8=(t+1)%8 by omega] at a
  exact a

private theorem boundary (t : Nat) (b : Bool) (h : t%8=7 → b=false) :
    localRule (wall t 1) (clock t) b=wall (t+1) 0 := by
  have a : ∀ d : Fin 8, ∀ v : Bool, (d.val=7 → v=false) →
      localRule (wall d.val 1) (clock d.val) v=wall (d.val+1) 0 := by decide
  have e := a ⟨t%8,by omega⟩ b h
  simp only [wall,clock,Nat.mod_mod,show (t%8+1)%8=(t+1)%8 by omega] at e
  exact e

theorem one (t x : Nat) (safe : t%8=7 → x.testBit 0=false) :
    step (state t x) = state (t+1) (tick (clock t) x) := by
  funext i
  by_cases lt : i<0
  · rw [step,left _ _ (by omega),left _ _ (by omega),left _ _ (by omega),
      left _ _ (by omega),show (-(i-1)).toNat=(-i).toNat+1 by omega,
      show (-(i+1)).toNat=(-i).toNat-1 by omega,inside _ _ (by omega)]
  by_cases e : i=0
  · subst i
    rw [step,left _ _ (by decide),center,show (0:Int)+1=1 by decide,edge,
      left _ _ (by decide)]
    exact boundary _ _ safe
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [right,step,right,show (1:Int)+↑j+1=1+↑(j+1:Nat) by omega,right]
  cases j with
  | zero =>
    rw [show (1:Int)+↑(0:Nat)-1=0 by decide,center,tick_zero]
  | succ k =>
    rw [show (1:Int)+↑(k+1:Nat)-1=1+↑k by omega,right,tick_next]

def sweep (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => tick (clock t) (sweep x t)

def next (x : Nat) := sweep x 8

def word (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => next (word x n)

abbrev Ready (x : Nat) : Prop := x.testBit 1=x.testBit 0 ∧
  (x.testBit 0=false → x.testBit 2=false)

def operand (x : Nat) := !x.testBit 2 && !x.testBit 3 && x.testBit 4

def nand (a b : Bool) := !(a && b)

def Agree (x y n : Nat) : Prop := ∀ i, i<n → x.testBit i=y.testBit i

theorem Agree.tick {x y n : Nat} (h : Agree x y (n+1)) (c : Bool) :
    Agree (Watched.tick c x) (Watched.tick c y) n := by
  intro i hi
  cases i with
  | zero => rw [tick_zero,tick_zero,h _ (by omega),h _ (by omega)]
  | succ i => rw [tick_next,tick_next,h _ (by omega),h _ (by omega),h _ (by omega)]

theorem Agree.sweep {x y n t : Nat} (h : Agree x y (n+t)) :
    Agree (Quick.sweep x t) (Quick.sweep y t) n := by
  induction t generalizing n with
  | zero => exact h
  | succ t ih =>
    rw [Quick.sweep,Quick.sweep]
    exact (ih (n:=n+1) (by rw [show n+1+t=n+(t+1) by omega];exact h)).tick _

theorem Agree.truncate (x n : Nat) : Agree x (x%2^n) n := by
  intro i hi
  rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

end Rule30.Quick
