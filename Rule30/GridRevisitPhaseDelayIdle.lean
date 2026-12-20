import Rule30.GridRevisitPhaseDelayScan

/-!
The idle station never displays a report. Check every offset of
two successive opcode slots in parallel by storing in bit i whether
a candidate word still matches there. This admits an arbitrary
sequence of all four opcodes.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Scan
open HiddenFollow.Phase
open Unary (Program Op)
open Plan.Packed (ones ones_bit join)

def dark (v : Program) (t b : Nat) :=
  let d := t+174-b
  let m := d/4983
  let k := d%4983
  let p := 18+32*m+t
  if k<1194 then (body true p).testBit (1193-k)
  else (Unary.body (v m) (p+13)).testBit (4982-k)

def field (a b : Op) (p : Nat) :=
  join 1 3789 (Unary.body a (p+13)) (join 1 1194 (body true p) (Unary.body b (p+15)))

def candidates (q : Nat) (d : Bool) : Nat → Nat
  | 0 => ones 4983
  | n+1 => candidates q d n &&&
      (if (pattern d).testBit n then q >>> n else (q >>> n) ^^^ ones 4983)

private theorem track {q i n : Nat} {d : Bool} (l : i<4983)
    (e : ∀b,b<n → q.testBit (i+b)=(pattern d).testBit b) :
    (candidates q d n).testBit i=true := by
  induction n with
  | zero => rw [candidates,ones_bit,decide_eq_true l]
  | succ n ih =>
    rw [candidates,Nat.testBit_and,ih (fun b k => e b (by omega)),Bool.true_and]
    split <;> rename_i w
    · rw [Nat.testBit_shiftRight,Nat.add_comm n i,e n (by omega),w]
    rw [Nat.testBit_xor,Nat.testBit_shiftRight,Nat.add_comm n i,e n (by omega),ones_bit,
      decide_eq_true l,Bool.eq_false_iff.mpr w]
    rfl

set_option exponentiation.threshold 5000
set_option maxRecDepth 12000
set_option maxHeartbeats 32000000
set_option Elab.async false

private theorem cells (a b : Op) : ∀p : Fin 34,∀d,candidates (field a b p.val) d 17=0 := by
  cases a <;> cases b <;> decide +kernel

private theorem clear_field (a b : Op) (p : Nat) (d : Bool) :
    candidates (field a b p) d 17=0 := by
  have e := cells a b ⟨p%34,by omega⟩ d
  simp only [field,Unary.body,body,Nat.mod_mod,show (p%34+13)%34=(p+13)%34 by omega,
    show (p%34+15)%34=(p+15)%34 by omega] at e ⊢
  exact e

private theorem lo {n i x y : Nat} (l : i<n) :
    (join 1 n x y).testBit i=x.testBit i := by
  simpa only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] using
    (Plan.Packed.join_left (x:=x) (y:=y) (show 0<1 by decide) l)

private theorem hi {n i x y : Nat} (l : n≤i) :
    (join 1 n x y).testBit i=y.testBit (i-n) := by
  simpa only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] using
    (Plan.Packed.join_right (x:=x) (y:=y) (L:=1) (j:=0) l)

theorem reading (v : Program) (t b : Nat) (l : b<17) :
    let m := (t+174)/4983
    let z := (t+174)%4983
    (field (v m) (v (m-1)) (18+32*m+t)).testBit (4982-z+b)=dark v t b := by
  let m := (t+174)/4983
  let z := (t+174)%4983
  have e : t+174=4983*m+z := by unfold m z;omega
  have u : z<4983 := by unfold z;omega
  dsimp only [field,dark]
  by_cases h : b≤z
  · rw [show (t+174-b)/4983=m by omega,show (t+174-b)%4983=z-b by omega]
    split
    · rw [hi (by unfold z at *;omega),lo (by unfold z at *;omega),
        show 4982-z+b-3789=1193-(z-b) by omega]
    rw [lo (by unfold z at *;omega),show 4982-z+b=4982-(z-b) by omega]
  rw [show (t+174-b)/4983=m-1 by omega,show (t+174-b)%4983=4983+z-b by omega,
    if_neg (by omega),hi (by unfold z at *;omega),hi (by unfold z at *;omega),
    show 4982-z+b-3789-1194=4982-(4983+z-b) by omega,
    Unary.body,Unary.body,show (18+32*m+t+15)%34=(18+32*(m-1)+t+13)%34 by omega]

theorem mismatch (v : Program) (t : Nat) (d : Bool) :
    ∃b,b<17 ∧ dark v t b≠(pattern d).testBit b := by
  apply Classical.byContradiction
  intro h
  let m := (t+174)/4983
  let z := (t+174)%4983
  have f : ∀b,b<17 →
      (field (v m) (v (m-1)) (18+32*m+t)).testBit (4982-z+b)=(pattern d).testBit b := by
    intro b l
    rw [reading v t b l]
    exact Classical.byContradiction (fun e => h ⟨b,l,e⟩)
  have y := track (i:=4982-z) (by omega) f
  rw [clear_field,Nat.zero_testBit] at y
  exact Bool.noConfusion y

def idle := dark loop

theorem blank (t : Nat) (d : Bool) : ∃b,b<17 ∧ idle t b≠(pattern d).testBit b :=
  mismatch loop t d

end Rule30.Grid.Revisit.PhaseCounter.Delay.Scan
