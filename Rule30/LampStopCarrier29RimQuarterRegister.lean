import Rule30.LampStopCarrier29RimQuarterReceiver

/-! A nine-ray periodic orbit holding an independently seeded binary octet.
One idle period adds one. The arrival toggles the high bit conditionally,
with the two low bits preserved. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Register
open Rearm (West)

def code (u : Nat) := (([136,210,212,142,392,466,468,398] : List Nat)[u%8]?).getD 0
def tick (q : Carry) (x : Nat) :=
  (x ^^^ (x<<<1 ||| x<<<2 ||| (if q=hot then 3 else if q=warm then 1 else 0)))%2^9
def evolve (u : Nat) (v : Trace) := v.foldl (fun a q => tick q a) u
def Data (x : Row) (n p : Nat) :=
  ∀i : Nat,i<9 → x (-↑(n+i:Nat))=p.testBit i

def read (x : Row) (n : Nat) :=
  (x (-↑(n+1:Nat))).toNat+2*(x (-↑(n+2:Nat))).toNat+4*(x (-↑(n+8:Nat))).toNat

def after (u : Nat) (b e : Bool) (t : Nat) := evolve (code u) ((marker b e).take t)
def mask (u : Nat) (b e : Bool) := (b || e) && !(u.testBit 1)
def change (u : Nat) (b e : Bool) := u%8 ^^^ (4*(mask (u%8) b e).toNat)

theorem inc (u : Nat) : evolve (code u) Threshold.untouched=code (u+1) := by
  have t : ∀j : Fin 8, evolve (code j.val) Threshold.untouched=code (j.val+1) := by
    decide +kernel
  have h := t ⟨u%8,by omega⟩
  simp only [code,Nat.mod_mod,show (u%8+1)%8=(u+1)%8 by omega] at h
  exact h

def raw (u : Nat) :=
  (u.testBit 1).toNat+2*(u.testBit 2).toNat+4*(u.testBit 8).toNat

theorem decoded (u : Nat) : raw (code u)=u%8 := by
  have f : ∀j : Fin 8,raw (code j.val)=j.val := by decide +kernel
  have h := f ⟨u%8,by omega⟩
  simp only [code,Nat.mod_mod] at h
  exact h

theorem eight (u : Nat) (b e : Bool) :
    raw (after u b e 8)=change u b e ∧
    (after u b e 8).testBit 0=(!e) ∧
    (after u b e 8).testBit 1=(code u).testBit 1 ∧
    (after u b e 8).testBit 2=(code u).testBit 2 ∧
    (after u b e 8).testBit 8=((code u).testBit 8 ^^ mask (u%8) b e) := by
  have h : ∀i : Fin 8,∀b e : Bool,
    raw (after i.val b e 8)=change i.val b e ∧
    (after i.val b e 8).testBit 0=(!e) ∧
    (after i.val b e 8).testBit 1=(code i.val).testBit 1 ∧
    (after i.val b e 8).testBit 2=(code i.val).testBit 2 ∧
    (after i.val b e 8).testBit 8=((code i.val).testBit 8 ^^ mask (i.val%8) b e) := by
    decide +kernel
  have f := h ⟨u%8,by omega⟩ b e
  simp only [after,code,change,Nat.mod_mod] at f
  exact f

variable {x : Row} {n p t : Nat} {q : Carry} {v : Trace}

theorem Data.decoded (a : Data x n p) : read x n=raw p := by
  rw [read,a _ (by decide),a _ (by decide),a _ (by decide)]
  rfl

theorem Data.next (a : Data x n p) (h : trit x n 0=q) :
    Data (frame x 1) n (tick q p) := by
  intro i hi
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at h
  rw [Three.drift x 0,Ruler.origin,tick,Nat.testBit_mod_two_pow,
    decide_eq_true hi,Bool.true_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,a _ hi,←h]
  congr 1
  cases i with
  | zero =>
    rw [show -↑(n+0:Nat)+1=(1-↑n:Int) by omega,show -↑(n+0:Nat)+2=(2-↑n:Int) by omega]
    cases x (1-↑n) <;> cases x (2-↑n) <;> rfl
  | succ i =>
    cases i with
    | zero =>
      rw [show -↑(n+1:Nat)+1= (-↑(n+0:Nat):Int) by omega,
          show -↑(n+1:Nat)+2= (1-↑n:Int) by omega,a 0 (by decide)]
      cases x (1-↑n) <;> cases x (2-↑n) <;>
        simp [Growth.triple, show Nat.testBit 1 1=false by decide, show Nat.testBit 3 1=true by decide]
    | succ i =>
      have z (k : Nat) (l : k≤3) : k.testBit (i+2)=false := by
        apply Nat.testBit_lt_two_pow
        exact Nat.lt_of_lt_of_le (by omega : k<2^2)
          (Nat.pow_le_pow_right (by decide) (by omega))
      rw [show -↑(n+(i+2):Nat)+1= (-↑(n+(i+1):Nat):Int) by omega,
        show -↑(n+(i+2):Nat)+2= (-↑(n+i:Nat):Int) by omega,
        a (i+1) (by omega),a i (by omega),
        z _ (by split <;> first | decide | split <;> decide)]
      simp

theorem Data.run (a : Data x n p) (h : Shows x n v) :
    Data (frame x v.length) n (evolve p v) := by
  induction v generalizing x p with
  | nil => rw [List.length_nil,Ruler.origin];exact a
  | cons q v ih =>
    have g : Shows (frame x 1) n v := by
      intro i l
      have z := h (i+1) (by simp;omega)
      rw [List.getElem_cons_succ] at z
      rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,Nat.add_comm]
      exact z
    rw [List.length_cons,Nat.add_comm,Ruler.add]
    exact ih (a.next (h 0 (by simp))) g

theorem Data.until (a : Data x n p) (h : Shows x n v) (l : t≤v.length) :
    Data (frame x t) n (evolve p (v.take t)) := by
  have j : Shows x n (v.take t) := by
    intro i u
    rw [List.getElem_take]
    exact h i _
  have d := a.run j
  rw [List.length_take,Nat.min_eq_left l] at d
  exact d

end Adjust.Quarter.Register
end Rule30.LampStop.Carrier29.Rim
