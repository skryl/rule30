import Rule30.Simulation

/-!
A fixed left controller watches a word of unbounded length. Every four
ticks the first four bits are compared, the whole word is rewritten
and four new positions are occupied. A match is reported immediately
on the stationary pair 01. No time limit occurs in the initial row.
-/
namespace Rule30.Watched

/-- Bits are in increasing site order, starting at site 1. -/
def tick (c : Bool) (x : Nat) :=
  ((x <<< 1) ||| c.toNat) ^^^ (x ||| (x >>> 1))

def clock (t : Nat) := decide (t%4≠0)

/-- Four time phases in low-bit-first order at each of seven sites. -/
def trace (i : Nat) : Nat :=
  match i with
  | 0 => 14 | 1 => 10 | 2 => 3 | 3 => 2 | 4 => 2 | 5 => 3 | _ => 9

def wall (t : Nat) (i : Int) := (trace (i%7).toNat).testBit (t%4)

def state (t x : Nat) : Row := fun i =>
  if i≤0 then wall t i else x.testBit (i-1).toNat

theorem left (t x : Nat) {i : Int} (h : i≤0) :
    state t x i=wall t i := if_pos h

theorem right (t x i : Nat) :
    state t x (1+↑i)=x.testBit i := by
  rw [state,if_neg (by omega),show ((1:Int)+↑i-1).toNat=i by omega]

theorem center (t x : Nat) : state t x 0 = clock t := by
  rw [left _ _ (by decide)]
  exact (show ∀ i : Fin 4, (14:Nat).testBit i.val=decide (i.val≠0) by decide) ⟨_,Nat.mod_lt _ (by decide)⟩

theorem edge (t x : Nat) : state t x 1 = x.testBit 0 := right t x 0

private theorem in_wall (t : Nat) (i : Int) :
    localRule (wall t (i-1)) (wall t i) (wall t (i+1))=wall (t+1) i := by
  have a : ∀ k : Fin 7, ∀ u : Fin 4,
      localRule ((trace ((k.val+6)%7)).testBit u.val)
        ((trace k.val).testBit u.val) ((trace ((k.val+1)%7)).testBit u.val) =
      (trace k.val).testBit ((u.val+1)%4) := by decide +kernel
  have e := a ⟨(i%7).toNat,by omega⟩ ⟨t%4,by omega⟩
  simp only at e
  rw [show ((i%7).toNat+6)%7=((i-1)%7).toNat by omega,
    show ((i%7).toNat+1)%7=((i+1)%7).toNat by omega,
    show (t%4+1)%4=(t+1)%4 by omega] at e
  exact e

theorem tick_zero (x : Nat) (c : Bool) :
    (tick c x).testBit 0 = localRule c (x.testBit 0) (x.testBit 1) := by
  cases c <;> simp [tick,localRule,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_shiftRight,Nat.testBit_shiftLeft]

theorem tick_next (x : Nat) (c : Bool) (i : Nat) :
    (tick c x).testBit (i+1) =
    localRule (x.testBit i) (x.testBit (i+1)) (x.testBit (i+2)) := by
  have lo : c.toNat.testBit (i+1)=false :=
    Nat.testBit_lt_two_pow (by
      have a := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤i+1 by omega)
      cases c <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega)
  simp only [tick,localRule,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft,lo,show 1+(i+1)=i+2 by omega,decide_eq_true (show 1≤i+1 by omega),
    Bool.true_and,Nat.add_sub_cancel,Bool.or_false]

theorem one (t x : Nat) (safe : t%4=0 → x.testBit 0=false) :
    step (state t x) = state (t+1) (tick (clock t) x) := by
  funext i
  by_cases lt : i<0
  · rw [step,left _ _ (by omega),left _ _ (by omega),left _ _ (by omega),left _ _ (by omega),in_wall]
  by_cases e : i=0
  · subst i
    rw [step,left _ _ (by decide),center,show (0:Int)+1=1 by decide,edge,
      left _ _ (by decide),←in_wall,←left t x (i:=0) (by decide),center]
    by_cases h : t%4=0
    · rw [safe h,show wall t (0+1)=false by rw [wall,h];rfl]
    simp [localRule,clock,h]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [right,step,right,show (1:Int)+↑j+1=1+↑(j+1:Nat) by omega,right]
  cases j with
  | zero =>
    rw [show (1:Int)+↑(0:Nat)-1=0 by decide,center,tick_zero]
  | succ k =>
    rw [show (1:Int)+↑(k+1:Nat)-1=1+↑k by omega,right,tick_next]

def pass (w : Nat) := tick true (tick true (tick true (tick false (w <<< 1))))
def next (w : Nat) := pass w >>> 1
def mark (w : Nat) := !(w.testBit 0 || w.testBit 1) && (w.testBit 2 || w.testBit 3)
def row (w : Nat) := state 0 (w <<< 1)

theorem contact (w : Nat) : (pass w).testBit 0=mark w := by
  simp only [pass,tick_zero,tick_next,localRule,Nat.testBit_shiftLeft,mark]
  cases w.testBit 0 <;> cases w.testBit 1 <;> cases w.testBit 2 <;> cases w.testBit 3 <;> rfl

theorem output (w : Nat) : run (row w) 4 = state 0 (pass w) := by
  rw [row,run,run,run,run,run,one _ _ (by simp [Nat.testBit_shiftLeft]),
    one _ _ (by intro h;omega),one _ _ (by intro h;omega),one _ _ (by intro h;omega)]
  funext i
  rfl

theorem reset (w : Nat) (h : mark w=false) :
    run (row w) 4=row (next w) := by
  have e : (next w <<< 1)=pass w := by
    apply Nat.eq_of_testBit_eq
    intro j
    cases j with
    | zero => rw [contact,h];simp [Nat.testBit_shiftLeft]
    | succ j =>
      simp [next,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
        show 1+j=j+1 by omega]
  rw [output,row,e]

end Rule30.Watched
