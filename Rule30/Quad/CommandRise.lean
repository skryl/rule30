import Rule30.Quad.CommandLimit
import Rule30.Quad.RisingStages

/-!
The incoming data bit at a growing address controls whether the
following gate at the next growing address can use its data bit.
Both observations are at ordinary times on the original row. The
comparison edits only the first address.
-/
namespace Rule30.Quad.Command.Rise
open Rising (Bounded delay depth offset target factor shift)
open Remote.Store (Same)
open Fresh (assign)
open Compact (alarm)

def time (r n : Nat) := n*272+offset r n
def distance (r n : Nat) := delay (depth r n)*factor+272
def atGate (x : Row) (r n : Nat) := run x (time r n)
def vary (x : Row) (r n : Nat) (d : Bool) :=
  assign (atGate x r n) (↑(offset r n)+7) d
def received (x : Row) (r n : Nat) (d : Bool) :=
  run (vary x r n d) (distance r n)
def inspect (x : Row) (D : Nat) (d : Bool) :=
  run (assign x (↑D+7) d) 8 (↑D+1)
def activeAt (x : Row) (D : Nat) := inspect x D false≠inspect x D true

variable {x y z : Row} {r n D : Nat} {P : Program} {p d : Bool} {v : Motion.Tape}

theorem interval (r n : Nat) : time r n+distance r n=time r (n+1) := by
  rw [time,time,Rising.extend,distance,Nat.succ_mul,target,offset];omega

theorem aligned (h : Bounded x r) (n : Nat) :
    Same (shift (atGate x r n) (offset r n)) (run x (n*272)) (-512) := by
  rw [atGate,time,run_add,offset]
  exact Rising.shifted (h.after _) (by unfold depth;omega)

theorem follow (h : Bounded x r) (bound : 7≤r) (n : Nat) (d : Bool) :
    Same (shift (received x r n d) (offset r (n+1)))
      (run (assign (run x (n*272)) 7 d) 272) (-240) := by
  have u := Rising.replace (aligned h n) 7 d
  have b : Bounded (vary x r n d) (r+n*272+offset r n) := by
    have a := h.after (time r n)
    rw [time,←Nat.add_assoc] at a
    exact a.replace _ (by omega) _
  have w := Rising.travel (r:=r+n*272) (m:=depth r n) u b (by unfold depth;omega) factor
  have z := Rising.onward w 272
  rw [←run_add] at z
  rw [Rising.extend,target]
  exact z

theorem actual (h : Bounded x r) (n : Nat) :
    received x r n (data x n)=atGate x r (n+1) := by
  have a : vary x r n (data x n)=atGate x r n := by
    funext i
    rw [vary,assign]
    split
    · subst i
      have e := aligned h n 7 (by decide)
      rw [shift,Remote.Store.view] at e
      exact e.symm
    rfl
  rw [received,a,atGate,atGate,←run_add,interval]

theorem sensor (h : Same (shift x D) y (-240)) (b : Bool)
    (e : y 1=b) : x (↑D+1)=b := (h 1 (by decide)).trans e

theorem readout {m : Int} (h : Same (shift x D) y m)
    (lo : m≤ -33) {op : Op} (u : Input y (controller op v) p) :
    x (↑D+6)=(!p) ∧ x (↑D+7)=y 7 ∧
    run x 8 (↑D+1)=apply op p (y 7) ∧
    (alarm.fires (shift (run x 8) D) ↔ apply op p (y 7)=true) ∧
    ∀ q, inspect x D q=apply op p q := by
  have a := Rising.onward h 8
  have b : Same (shift (run x 8) D) (run y 8) (-25) := fun i hi => a i (by omega)
  refine ⟨(h 6 (by omega)).trans u.data,h 7 (by omega),(b 1 (by decide)).trans u.run8.2,?_,?_⟩
  · have z : Read (run y 8) v := u.run8.1
    rw [Rising.gate b,Compact.fires,and_iff_right z.marker,u.run8.2]
  intro q
  have c := Rising.onward (Rising.replace h 7 q) 8
  exact (c 1 (by omega)).trans (u.set q).1

def At (x : Row) (D : Nat) (op : Op) (p : Bool) :=
  x (↑D+6)=(!p) ∧ run x 8 (↑D+1)=apply op p (x (↑D+7)) ∧
  (alarm.fires (shift (run x 8) D) ↔ apply op p (x (↑D+7))=true) ∧
  ∀ q, inspect x D q=apply op p q

theorem gate {m : Int} (h : Same (shift x D) y m)
    (lo : m≤ -33) {op : Op} (u : Input y (controller op v) p) : At x D op p := by
  obtain ⟨a,b,c,e,f⟩ := readout h lo u
  unfold At
  rw [b]
  exact ⟨a,c,e,f⟩

theorem sender (h : Bounded x r) (u : Input x P.wire p) (n : Nat) (d : Bool) :
    let y := vary x r n d
    let D := offset r n
    let b := apply (current P n).op (prior x n) d
    y (↑D+7)=d ∧ run y 8 (↑D+1)=b ∧ (alarm.fires (shift (run y 8) D) ↔ b=true) := by
  have w := continuing u n
  rw [(current P n).begin] at w
  obtain ⟨_,a,b,c,_⟩ := readout (Rising.replace (aligned h n) 7 d) (by decide) (w.slot d)
  have e : assign (run x (n*272)) 7 d 7=d := by simp [assign]
  rw [e] at a b c
  exact ⟨a,b,c⟩

theorem receiver (h : Bounded x r) (bound : 7≤r) (u : Input x P.wire p)
    (n : Nat) (d : Bool) :
    At (received x r n d) (offset r (n+1)) (current P (n+1)).op
      (apply (current P n).op (prior x n) d) := by
  have w := continuing u n
  rw [(current P n).begin] at w
  have z := (w.set d).2
  rw [(current P n).rotate.begin] at z
  exact gate (follow h bound n d) (by decide) z

theorem At.activated {op : Op} (h : At x D op p) (s : selective op) :
    activeAt x D ↔ p=true := by
  rw [activeAt,h.2.2.2,h.2.2.2]
  rcases s with e|e|e|e <;> rw [e] <;> cases p <;> decide

theorem linked (h : Bounded x r) (bound : 7≤r) (u : Input x P.wire p)
    (n : Nat) (s : selective (current P (n+1)).op) (d : Bool) :
    activeAt (received x r n d) (offset r (n+1)) ↔
      apply (current P n).op (prior x n) d=true :=
  (receiver h bound u n d).activated s

end Rule30.Quad.Command.Rise
