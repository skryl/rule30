import Rule30.Quad.ReachTest

/-!
Classification of the last eight ticks of the stationary read. At tick
27 the low nine sites can have only 28 words. Five paths cover them.
Each starts at site 5 and reaches a final direct input.
-/
namespace Rule30.Quad.Reach.Test
open Station (Ready)
open Compact (processor drive AtRead)
open Center.Masks (repeatBlock repeat_bit)
open Center.Reverse (word short)
open Center (word_bit driven_bit)
open Packet (Has)

private def initial := Motion.words 27 0x17fff5 0x7000000
private def allow : Nat :=
  0x20022002000220000000000200020002000220020000000200000002000000020000200200022000200000020000000200002002000000022000000200000002

set_option maxRecDepth 90000 in
set_option maxHeartbeats 35000000 in
private theorem checked (b : Bool) :
    ReturnMemory.outgoing b &&&
      Motion.scan 13 (repeatBlock 512 allow 4) initial=ReturnMemory.outgoing b :=
  by decide +revert +kernel

def hit (a t j : Nat) :=
  (drive ((drive a 252 t) ^^^ 2^(j-1)) 63 (8-t)).testBit 0 ≠
    (drive a 252 8).testBit 0

def clear (a t j : Nat) := (drive a 252 t).testBit (j-1)=false

def valid (a : Nat) := hit a 4 5 ∨
    (clear a 3 4 ∧ hit a 4 4) ∨
    (clear a 0 4 ∧ clear a 1 3 ∧ hit a 3 4) ∨
    (clear a 0 4 ∧ clear a 1 3 ∧ clear a 2 2 ∧ hit a 3 2) ∨
    (clear a 1 4 ∧ hit a 2 4)

instance (a : Nat) : Decidable (valid a) := by
  unfold valid hit clear
  infer_instance

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem table : ∀ i : Fin 512, allow.testBit i.val=true → valid i.val :=
  by decide +kernel

variable {x : Row} {b : Bool} {a c n t : Nat}

theorem possibilities (h : Ready x processor b) :
    ∃ a, Has (run x 27) 1 9 a ∧ valid a := by
  have v := h.left
  rw [←Station.fixed] at v
  let u := Adapter.entry (processor.driver.run (ReturnMemory.departing
    (Station.wire processor) processor.length))
  have p : Motion.Left x 0 (Motion.code (Motion.code u (Probe.expose.drop 27)) initial) := v
  let m := word (run x 27) 1 13
  have e := (p.execute (by decide : 0<13) (Motion.restrict h.data (checked b))).2
  change (repeatBlock 512 allow 4).testBit m=true at e
  rw [repeat_bit,Bool.and_eq_true] at e
  refine ⟨m % 512,?_,table ⟨_,Nat.mod_lt m (by decide)⟩ e.2⟩
  intro i hi
  rw [show 512=2^9 by decide,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact word_bit _ _ (by omega)

theorem run_prefix (h : Has x 1 n a) (p : ∀ i<t, run x i 0=c.testBit i)
    (ht : t≤n) : Has (run x t) 1 (n-t) (drive a c t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have w := ih (fun i hi => p _ (by omega)) (by omega)
    intro i hi
    rw [drive,driven_bit,w i (by omega),w (i+1) (by omega),run,step,
      show (1:Int)+↑(i+1)=1+↑i+1 by omega]
    by_cases e : i=0
    · subst i
      simp [p t (by omega)]
    rw [if_neg e,w (i-1) (by omega),show (1:Int)+↑(i-1)=1+↑i-1 by omega]

theorem body (h : Ready x processor b) (w : Has (run x 27) 1 9 a)
    (ht : t≤8) : Has (run x (27+t)) 1 (9-t) (drive a 252 t) := by
  rw [run_add]
  apply run_prefix w _ (by omega)
  intro i hi
  have v := h.left
  rw [←Station.fixed] at v
  rw [←run_add,(Probe.ready v h.data).2 _ (by omega),show 252=Probe.pattern >>> 27 by decide,
      Nat.testBit_shiftRight]

theorem untouched (h : Ready x processor b) : AtRead (run x 35) := by
  have v := h.left
  rw [←Station.fixed] at v
  exact (Probe.ready v h.data).1

theorem high (h : Ready x processor b) (s : Nat) (l : 29≤s) (r : s<35) :
    run x s 0=true := by
  have v := h.left
  rw [←Station.fixed] at v
  rw [(Probe.ready v h.data).2 _ r]
  have a : ∀ i : Fin 35, 29≤i.val → Probe.pattern.testBit i.val=true := by decide +kernel
  exact a ⟨_,r⟩ l

end Rule30.Quad.Reach.Test
