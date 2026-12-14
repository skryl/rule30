import Rule30.CompassFourTerminal

/-!
A finite kernel check of marker exclusion. The right-hand word
has two low ones followed by 17 unrestricted bits. Those 19 bits
determine the first 9 bits through tick 10. Run all 131,072
possibilities in separate lanes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Signed.Marker
open Plan.Packed (ones ones_bit)
open Quick.Decade (cycle)

def lanes := 2^17
def column : Nat → Nat
  | 0 => 0
  | n+1 => joinBit lanes (stripe (16-n) 17) (column n)

def initial := joinBit lanes (ones lanes) (joinBit lanes (ones lanes) (column 17))

def repeatBit (b : Bool) := if b then ones lanes else 0

def advance (c : Bool) (v : Nat) :=
  ((v <<< lanes) ||| repeatBit c) ^^^ (v ||| (v >>> lanes))

def plane : Nat → Nat
  | 0 => initial
  | t+1 => advance (cycle t).1 (plane t)

def errors (v : Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let changed := (v >>> (lanes*i)) ^^^ repeatBit ((167:Nat).testBit i)
    (changed &&& ones lanes) ||| errors v i

theorem repeatBit.here (b : Bool) {j : Nat} (hj : j<lanes) :
    (repeatBit b).testBit j=b := by cases b <;> simp [repeatBit,hj]

theorem repeatBit.later (b : Bool) {j : Nat} (hj : lanes≤j) :
    (repeatBit b).testBit j=false := by cases b <;> simp [repeatBit,Nat.not_lt.mpr hj]

theorem column.bit (n : Nat) (hn : n≤17) {j : Nat} (hj : j<lanes)
    (i : Nat) (hi : i<n) :
    (column n).testBit (lanes*i+j)=j.testBit (17-n+i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [column,Nat.mul_zero,Nat.zero_add,joinBit.here hj,stripe.correct _ _ _ hj]
      congr 1
      omega
    | succ i =>
      rw [column,joinBit.later,ih (by omega) _ (by omega)]
      congr 1
      omega

def Fits (v x j n : Nat) := ∀ i<n, v.testBit (lanes*i+j)=x.testBit i

theorem input {x : Nat} (a : x.testBit 0=true) (b : x.testBit 1=true) :
    Fits initial x ((x >>> 2)%lanes) 19 := by
  let j := (x >>> 2)%lanes
  have hj : j<lanes := Nat.mod_lt _ (by decide)
  intro i hi
  change initial.testBit (lanes*i+j)=_
  match i with
  | 0 => rw [initial,Nat.mul_zero,Nat.zero_add,joinBit.here hj,ones_bit,decide_eq_true hj,a]
  | 1 =>
    rw [initial,joinBit.later _ _ _ _ 0,Nat.mul_zero,Nat.zero_add,joinBit.here hj,
      ones_bit,decide_eq_true hj,b]
  | i+2 =>
    rw [initial,joinBit.later,joinBit.later,column.bit _ (by decide) hj i (by omega)]
    rw [show 17-17+i=i by omega]
    unfold j lanes
    rw [Nat.testBit_mod_two_pow,decide_eq_true (show i<17 by omega),Bool.true_and,
      Nat.testBit_shiftRight,show 2+i=i+2 by omega]

theorem Fits.next {v x j n : Nat} (h : Fits v x j (n+1)) (hj : j<lanes) (c : Bool) :
    Fits (advance c v) (Watched.tick c x) j n := by
  intro i hi
  rw [advance,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  cases i with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add,decide_eq_false (Nat.not_le.mpr hj),Bool.false_and,
      repeatBit.here c hj,Bool.false_or,Watched.tick_zero]
    have a := h 0 (by omega)
    have b := h 1 (by omega)
    simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one] at a b
    rw [a,b];rfl
  | succ i =>
    have lo : lanes≤lanes*(i+1)+j := by rw [Nat.mul_succ];omega
    rw [decide_eq_true lo,Bool.true_and,repeatBit.later _ lo,Bool.or_false,
      show lanes*(i+1)+j-lanes=lanes*i+j by rw [Nat.mul_succ];omega,
      show lanes+(lanes*(i+1)+j)=lanes*(i+2)+j by rw [Nat.mul_succ lanes (i+1)];omega,
      h i (by omega),h (i+1) (by omega),h (i+2) (by omega),Watched.tick_next]
    rfl

theorem aligned {x j : Nat} (h : Fits initial x j 19) (hj : j<lanes) (t : Nat) :
    Fits (plane t) (Quick.Decade.word x cycle t) j (19-t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro i hi
    rw [plane,Quick.Decade.word]
    rw [show 19-t=(19-(t+1))+1 by omega] at ih
    exact ih.next hj _ i hi

theorem errors.none {v j : Nat} (hj : j<lanes) (n : Nat)
    (matchAll : ∀ i<n, v.testBit (lanes*i+j)=(167:Nat).testBit i) :
    (errors v n).testBit j=false := by
  induction n with
  | zero => simp [errors]
  | succ n ih =>
    rw [errors,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,
      repeatBit.here _ hj,matchAll _ (by omega),ih (fun i hi => matchAll i (by omega))]
    simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
theorem checked : ∀ k : Fin 10, errors (plane (k.val+1)) 9=ones lanes := by
  decide +kernel

theorem absent {x : Nat} (a : x.testBit 0=true) (b : x.testBit 1=true)
    {t : Nat} (lo : 0<t) (hi : t≤10) :
    ¬∀ i<9, (Quick.Decade.word x cycle t).testBit i=(167:Nat).testBit i := by
  intro g
  have hj : (x >>> 2)%lanes<lanes := Nat.mod_lt _ (by decide)
  have e := errors.none (v:=plane t) hj 9 fun i h =>
    (aligned (input a b) hj t _ (by omega)).trans (g i h)
  have q := checked ⟨t-1,by omega⟩
  simp only [Nat.sub_add_cancel lo] at q
  rw [q,ones_bit,decide_eq_true hj] at e
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Four.Signed.Marker
