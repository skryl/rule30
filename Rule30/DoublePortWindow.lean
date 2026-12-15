import Rule30.DoublePortMasks

/-!
The launch restriction is time dependent. At every phase the two
low rays become an ordinary pair of independently writable parity
bits within 26 ticks. In fact the shorter C reading, within eight
ticks, already admits a one-cell B intervention.
-/
namespace Rule30.Double.Mask
open Ruler Rotor.Front.Pair.Compass
open Switch (Strip)
open Four (sweep)

private def sample (a : Fin 16) (f t p q : Bool) (d : Nat) :=
  sweep 1 (Port.mk a p (q ^^ f ^^ (t && p))).code d

private def both (a : Fin 16) (f t : Bool) (d : Nat) :=
  sample a f t false false d % 4 == 0 && sample a f t true false d % 4 == 2

private def firstBoth (a : Fin 16) (f t : Bool) :=
  ((List.range 27).find? (both a f t)).getD 27

/-- This address depends on the table and phase alone. -/
def window (m : Table) (a : Fin 16) := firstBoth a (bias m a) (twist m)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem paired : ∀ (a : Fin 16) (f t : Bool),
    firstBoth a f t≤26 ∧ ∀ p q : Bool,
    let x := sample a f t p q (firstBoth a f t)
    x.testBit 1=p ∧ x.testBit 0=q := by
  decide +kernel

theorem window_short (m : Table) (a : Fin 16) : window m a≤26 :=
  (paired a (bias m a) (twist m)).1

/-- The bound cannot be decreased for this calibration, even if
we only require the simultaneous raw read to work with C even. -/
theorem window_sharp :
    let m : Table := fun a => (0x64e7:Nat).testBit a.val
    ∀ d : Fin 26, ¬ ∀ p : Bool,
      let x := sweep 1 (code m ⟨7,p.toNat,0⟩) d.val
      x.testBit 1=p ∧ x.testBit 0=false := by
  decide +kernel

variable {x : Row} {j : Int}

theorem simultaneous (m : Table) (s : State) (h : Strip x j (code m s)) :
    frame x (window m s.a) (j+1)=s.p ∧ frame x (window m s.a) j=s.q := by
  obtain ⟨p,q⟩ := (paired s.a (bias m s.a) (twist m)).2 s.p s.q
  refine ⟨(h.after _ 1).trans p,?_⟩
  simpa only [Int.natCast_zero,Int.add_zero] using (h.after _ 0).trans q

private theorem other_parity (s : State) :
    ({s with b := s.b+1} : State).p=(!s.p) := by
  by_cases a : s.b%2=1 <;> simp [State.p,a] <;> omega

/-- At any common raw C read, the two candidate ports agree everywhere
except for ray 1. This works even when the B bit has opposite polarity. -/
theorem intervene (m : Table) (s : State) (h : Strip x j (code m s)) {d : Nat}
    (lo : (sweep 1 (code m s) d).testBit 0=
      (sweep 1 (code m {s with b := s.b+1}) d).testBit 0) :
    Strip (Switch.flip (frame x d) (j+1)) j
      (sweep 1 (code m {s with b := s.b+1}) d) := by
  let r : State := {s with b := s.b+1}
  let v := sweep 1 (code m s) d
  let w := sweep 1 (code m r) d
  change v.testBit 0=w.testBit 0 at lo
  have hi : v >>> 2=w >>> 2 := by
    have e : code m s >>> 2=code m r >>> 2 := by
      unfold r
      rw [other_b]
      split <;> simp [Nat.shiftRight_xor_distrib]
    unfold v w
    rw [← power_sweep,← power_sweep,power_shift,power_shift,e]
  have top (i : Nat) : v.testBit (2+i)=w.testBit (2+i) := by
    rw [← Nat.testBit_shiftRight,← Nat.testBit_shiftRight,hi]
  have mid : v.testBit 1≠w.testBit 1 := by
    intro e
    have same : v=w := by
      apply Nat.eq_of_testBit_eq
      intro i
      match i with
      | 0 => exact lo
      | 1 => exact e
      | i+2 => rw [Nat.add_comm]; exact top i
    unfold v w at same
    rw [← power_sweep,← power_sweep] at same
    have p := (same_residues.mp (power_inj same)).2.1
    exact (show ∀ b : Bool, b≠(!b) by decide) s.p (p.trans (other_parity s))
  intro i
  rw [Switch.flip,h.after]
  change (if _ then !(v.testBit i) else v.testBit i)=w.testBit i
  match i with
  | 0 => rw [if_neg (by omega)];exact lo
  | 1 =>
    rw [if_pos (by omega)]
    exact (show ∀ a b : Bool, a≠b → (!a)=b by decide) _ _ mid
  | i+2 => rw [if_neg (by omega),Nat.add_comm];exact top i

/-- After the intervention the ordinary dynamics complete a command
with the other B parity. No further cells need to change. -/
theorem finish (m : Table) (s : State) (h : Strip x j (code m s)) {d : Nat}
    (short : d≤64)
    (lo : (sweep 1 (code m s) d).testBit 0=
      (sweep 1 (code m {s with b := s.b+1}) d).testBit 0) :
    Strip (frame (Switch.flip (frame x d) (j+1)) (64-d)) j
      (code m (step m {s with b := s.b+1})) := by
  have v := (intervene m s h lo).after (64-d)
  rw [← power_sweep,← power_sweep,← power_plus,Nat.add_sub_of_le short,
    power_sweep,code_step] at v
  exact v

theorem short_write (m : Table) (s : State) (h : Strip x j (code m s)) :
    let d := delay m s.a
    Strip (frame (Switch.flip (frame x d) (j+1)) (64-d)) j
      (code m (step m {s with b := s.b+1})) := by
  apply finish m s h (Nat.le_trans (delay_short m s.a) (by decide))
  exact (observe m s).trans (observe m {s with b := s.b+1}).symm

private theorem window_read (m : Table) (s : State) :
    (sweep 1 (code m s) (window m s.a)).testBit 0=s.q :=
  ((paired s.a (bias m s.a) (twist m)).2 s.p s.q).2

/-- Both inputs are adjacent physical bits. Flipping just the B bit
then reverses both outputs, read side by side in the next command. -/
theorem window_write (m : Table) (s : State) (h : Strip x j (code m s)) :
    let d := window m s.a
    let y := frame x d
    let z := frame (Switch.flip y (j+1)) (64-d)
    let w := frame z (window m (State.down s.a))
    y (j+1)=s.p ∧ y j=s.q ∧ w (j+1)=(!(step m s).p) ∧ w j=(!(step m s).q) ∧
    Strip z j (code m (step m {s with b := s.b+1})) := by
  let r := {s with b := s.b+1}
  have z := finish m s h (Nat.le_trans (window_short m s.a) (by decide))
    ((window_read m s).trans (window_read m r).symm)
  obtain ⟨u,v⟩ := simultaneous m s h
  obtain ⟨k,l⟩ := simultaneous m (step m r) z
  have b : r.p=(!s.p) := other_parity s
  have p : (step m r).p=(!(step m s).p) := by
    rw [p_step,p_step,b]
    exact (show ∀ c d : Bool, ((!c) ^^ d)=(!(c ^^ d)) by decide) s.p (decide (s.a≠0))
  have q : (step m r).q=(!(step m s).q) := by
    rw [q_step,q_step,b]
    exact (show ∀ c d e : Bool, (c ^^ ((!d) ^^ e))=(!(c ^^ (d ^^ e))) by decide)
      s.q s.p (m s.a)
  exact ⟨u,v,k.trans p,l.trans q,z⟩

/-- When ray 3 is high, the next row inverts both rays 1 and 2.
The low ray thus toggles in two ticks exactly when those rays agree. -/
private theorem two_ticks (high : x (j+3)=true) :
    frame x 2 j=(x j ^^ (x (j+1) == x (j+2))) := by
  rw [show 2=1+1 by decide,add,Rotor.tick,Rotor.tick,Rotor.tick,Rotor.tick,
    show j+1+1=j+2 by omega,show j+1+2=j+3 by omega,show j+2+1=j+3 by omega,high]
  exact (show ∀ p q r s : Bool,
    ((p ^^ (q || r)) ^^ ((q ^^ (r || true)) || (r ^^ (true || s))))=
      (p ^^ (q == r)) by decide) _ _ _ _

/-- All phases use the very same two-tick gate. -/
theorem gate21 (m : Table) (s : State) (h : Strip x j (code m s)) :
    let y := frame x 21
    y (j+3)=true ∧ frame x 23 j=(y j ^^ (y (j+1) == y (j+2))) := by
  have e : frame x 21 (j+3)=true :=
    (h.after 21 3).trans ((show ∀ (a : Fin 16) (p q : Bool),
      (sweep 1 (Port.mk a p q).code 21).testBit 3=true by decide +kernel)
        (port m s).a (port m s).p (port m s).q)
  exact ⟨e,(congrFun (add x 21 2) j).trans (two_ticks e)⟩

private def pick (a : Fin 16) (t : Bool) :=
  if decide (a.val%8=4) ^^ t then 21 else 23

/-- Which side of the fixed gate admits a single B write? -/
def pairTime (m : Table) (a : Fin 16) := pick a (twist m)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem chosen : ∀ (a : Fin 16) (f t p q : Bool),
    (sample a f t p q (pick a t)).testBit 0 =
      (sample a f t (!p) q (pick a t)).testBit 0 := by
  decide +kernel

/-- Using only ticks 21 and 23, each phase needs just one cell
change. Unlike the simultaneous window, these two ticks may carry
either polarity of the register bits. -/
theorem pair_write (m : Table) (s : State) (h : Strip x j (code m s)) :
    let d := pairTime m s.a
    Strip (frame (Switch.flip (frame x d) (j+1)) (64-d)) j
      (code m (step m {s with b := s.b+1})) := by
  have t : pairTime m s.a≤64 := by unfold pairTime pick;split <;> decide
  apply finish m s h t
  change (sample s.a (bias m s.a) (twist m) s.p s.q _).testBit 0 =
    (sample s.a (bias m s.a) (twist m) ({s with b := s.b+1} : State).p s.q _).testBit 0
  rw [other_parity]
  exact chosen ..

end Rule30.Double.Mask
