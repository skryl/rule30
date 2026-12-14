import Rule30.Quad.CommandPhase

/-!
Any one instruction and either polarity of the preceding result
can be watched by a single fixed 40-site detector. Its occurrence
forces a regular phase marker eight ticks later. This excludes a
spurious report even at the seam between consecutive instructions.
-/
namespace Rule30.Quad.Command
open Motion (Tape)
open Packet (Has evolve)
open Plan.Packed (join)
open Compact (mark Phase)
open FastReturn (Agree)
open Center.Reverse (word short)

def header (op : Op) : Nat := match op with
  | .clear => 0x287fd51b
  | .erase => 0x754ee31b
  | .both => 0x20dfa1d2
  | .keep => 0x366d278ab
  | .invert => 0xa0dfa1d2
  | .nand => 0xe6d278ab
  | .imply => 0x17b3d8d1b
  | .set => 0x1b54ee31b

def signal (op : Op) (p : Bool) := join 1 34 (header op) (32*(!p).toNat)

def watch (op : Op) (p : Bool) : Detector :=
  ⟨-33,List.ofFn (fun i : Fin 40 => (signal op p).testBit i.val),by simp⟩

variable {x : Row} {p b : Bool} {op q : Op} {v : Tape} {P : Program}

theorem triggered : (watch op p).fires x ↔ Has x (-33) 40 (signal op p) := by
  constructor
  · intro h i hi
    have a := h ⟨i,by simp [watch,hi]⟩
    simpa only [watch,List.get_eq_getElem,List.getElem_ofFn] using a.symm
  intro h i
  have a := i.isLt
  simp only [watch,List.length_ofFn] at a
  simpa only [watch,List.get_eq_getElem,List.getElem_ofFn] using (h i.val a).symm

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem code (op : Op) : ∀ i : Fin 34,
    (header op).testBit i.val=Motion.code mark (issue op) (33-i.val) :=
  by cases op <;> decide +kernel

theorem Input.signal (h : Input x (controller op v) p) :
    Has x (-33) 40 (Command.signal op p) := by
  have z : Agree (sensor v) mark 26 := by
    intro i hi
    simp only [sensor,Adapter.entry,Adapter.feed,Adapter.write,mark,if_pos (show i<34 by omega)]
  have l : Has x (-33) 34 (header op) := by
    intro i hi
    have eq := (z.code_of (issue op)) (33-i) (by rw [length];omega)
    rw [show (-33:Int)+↑i=0-↑(33-i) by omega,h.left,controller,eq]
    exact code op ⟨_,hi⟩
  apply l.append (m:=6) (b:=32*(!p).toNat)
  intro i hi
  have a := congrArg (fun w : Nat => w.testBit i) h.guard
  change (word x 1 13 % 2^6).testBit i=(32*(!p).toNat).testBit i at a
  rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,
    Center.word_bit _ _ (show i<13 by omega)] at a
  exact a.symm

private theorem unique (op q : Op) (p b : Bool) :
    signal op p=signal q b → op=q ∧ p=b :=
  by cases op <;> cases q <;> decide +revert +kernel

theorem Input.watch (h : Input x (controller op v) p) :
    (Command.watch q b).fires x ↔ op=q ∧ p=b := by
  rw [triggered]
  constructor
  · intro a
    apply unique
    have small (o : Op) (d : Bool) : Command.signal o d<2^40 :=
      by cases o <;> decide +revert +kernel
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases lt : i<40
    · rw [h.signal _ lt,a _ lt]
    have le : 2^40≤(2:Nat)^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small op p) le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small q b) le)]
  rintro ⟨rfl,rfl⟩
  exact h.signal

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem future (op : Op) : ∀ p : Bool, ∀ d : Fin 4, ∀ i : Fin 26,
    (evolve (join 1 40 (signal op p) d.val) 8).testBit (25-i.val)=mark i.val :=
  by cases op <;> decide +kernel

theorem guarantees (h : (watch op p).fires x) : Phase (run x 8) := by
  let d := word x 7 2
  have a : Has x 7 2 d := fun _ lt => Center.word_bit _ _ lt
  have z := (triggered.mp h).append (m:=2) (b:=d) a
  have y := z.after (m:=26) 8 (by decide)
  intro i hi
  have e := y (25-i) (by omega)
  rw [show (-33:Int)+↑(8:Nat)+↑(25-i)= -↑i by omega] at e
  exact e.symm.trans (future op p ⟨d,short _ _ _⟩ ⟨i,hi⟩)

theorem timed (h : Input x P.wire p) (t : Nat) (q : Op) (b : Bool) :
    (watch q b).fires (run x t) ↔
      ∃ n, t=n*272 ∧ (current P n).op=q ∧ prior x n=b := by
  have w (n : Nat) : (watch q b).fires (run x (n*272)) ↔
      (current P n).op=q ∧ prior x n=b := by
    have z := continuing h n
    rw [(current P n).begin] at z
    exact z.watch
  constructor
  · intro a
    have z := guarantees a
    rw [←run_add] at z
    obtain ⟨n,e⟩ := (phase_iff h _).mp z
    have u : t=n*272 := by omega
    rw [u] at a
    exact ⟨n,u,(w n).mp a⟩
  rintro ⟨n,rfl,e⟩
  exact (w n).mpr e

end Rule30.Quad.Command
