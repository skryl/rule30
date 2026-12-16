import Rule30.CopperDeskShield

/-! Both 00 and 11 pass the first comparison to the second pair. Successful branches emit the same wave with a data-dependent start. -/
namespace Rule30.Copper.Desk
open Rotor.Front.Pair.Compass hiding bit base clock after
open Queue.Flare
open Queue.Flare.Drift.Meet (station)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (base trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit deadline)
open Packet (Has evolve)
open ForwardLoom.Bobbin.Fifo
open Center.Reverse (word)
set_option Elab.async false

variable {x : Row} {k : Nat} {a b c d e : Bool}

theorem size (a c d e : Bool) : offset a c d e≤22 ∧ offset a c d e%11=0 := by
  cases a <;> cases c <;> cases d <;> cases e <;> decide

def wider (a b c d e : Bool) := 0x8797ce216b796908 ^^^ (amended a b c d e <<< 64)

private theorem lead : ∀i : Fin 64,(0x8797ce216b796908 : Nat).testBit i.val=
    bit (-41+↑i.val) := by decide +kernel

theorem Pad.broad (h : Pad x k a b c d) (e : Bool) :
    Has (change x k e) (base k-127) 190 (wider a b c d e) := by
  intro i l
  rw [wider,Nat.testBit_xor,Nat.testBit_shiftLeft]
  by_cases q : 64≤i
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0x8797ce216b796908<2^64 by decide)
      (Nat.pow_le_pow_right (by decide) q)),Bool.false_xor,decide_eq_true q,Bool.true_and,
      (h.updated e) (i-64) (by omega)]
    congr 1;omega
  rw [decide_eq_false q,Bool.false_and,Bool.xor_false,
    show _=bit (-41+↑i) from lead ⟨i,by omega⟩,(h.lowerAt e) _ (by omega)]
  exact same (by omega)

set_option maxHeartbeats 20000000 in
private theorem goes : ∀a b c d e : Bool,output a b c d e=true →
    let v := wider a b c d e
    let t := 32+offset a c d e
    (evolve v t >>> (127-t))%32=0 ∧
    ∀i : Fin 127,i.val<127-t → (evolve v t).testBit i.val=bit (47+(↑i.val+↑t-127)) := by
  decide +kernel

theorem Pad.wave (h : Pad x k a b c d) (g : output a b c d e=true) :
    Wave (run (change x k e) (32+offset a c d e)) (base k) 0 := by
  let t := 32+offset a c d e
  have l : t≤54 ∧ t%11=10 := by have z := size a c d e;unfold t;omega
  have z := (h.broad e).after t (m:=190-2*t) (by omega)
  have f := goes a b c d e g
  rw [Wave,show center (base k) 0=base k by simp [center]]
  constructor
  · intro i b
    by_cases v : i<base k+5-↑t
    · rw [Cut.baseRun (h.lowerAt e) t _ v]
      exact same (by unfold Queue.Flare.phase;omega)
    let q : Fin 127 := ⟨(i-(base k-127+↑t)).toNat,by omega⟩
    have r := z q.val (by unfold q;dsimp;omega)
    rw [show base k-127+↑t+↑q.val=i by unfold q;dsimp;omega] at r
    rw [←r,f.2 q (by change q.val<127-t;unfold q;dsimp;omega)]
    change bit (47+(↑q.val+↑t-127))=bit (47+(i-base k))
    congr 1;unfold q;dsimp;omega
  rw [Cut.chip z (r:=127-t) (by omega) (by omega)]
  have a : (evolve (wider a b c d e) t >>> (127-t))%32=0 := f.1
  rw [show 2^5=32 from rfl,a]
  decide

theorem Pad.flight (h : Pad x k a b c d) (g : output a b c d e=true) (t : Nat) :
    Wave (run (change x k e) (32+offset a c d e+t)) (site (22*k)) t := by
  rw [run_add,show site (22*k)=base k by unfold site base;omega]
  simpa only [Nat.zero_add] using (h.wave g).run t

theorem Pad.early (h : Pad x k a b c d) (l : 0<k) {t : Nat} (u : t<55) (e : Bool) :
    column x k e t=clock t := by
  rw [column,splice]
  split
  · rw [trace,Cut.baseRun h.lower t _ (by unfold base;omega),clock]
    exact same (by unfold base;omega)
  rw [trace,Cut.baseRun (h.lowerAt e) (t-1) _ (by unfold base;omega),clock]
  exact same (by unfold base;omega)

end Rule30.Copper.Desk
