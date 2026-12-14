import Rule30.QuickLibraryCourierPath

/-!
All thirteen phases at which the signal can encounter an address.
The times below locate the first operation whose effect can depend on
the transmitted bit. Both the phase and the steering bit matter.
-/
namespace Rule30.Quick.Seven.Library.Courier
open Braid Seal

abbrev Distance := Fin 13

def delay (d : Distance) (q : Bool) : Nat :=
  match d.val with
  | 0 => if q then 9 else 8
  | 1 => if q then 10 else 9
  | 2 => 10
  | 3 => if q then 11 else 10
  | 4 => 11
  | 5 => if q then 12 else 11
  | 6 => 12
  | 7 => 13
  | 8 => if q then 13 else 14
  | 9 => 14
  | 10 => if q then 14 else 15
  | 11 => if q then 15 else 16
  | _ => if q then 15 else 17

def direct (d : Distance) (q : Bool) := q ^^ decide (d.val%2=1)

def sign (d : Distance) (q : Bool) : Bool :=
  (if q then 0x79e else 0x188d : Nat).testBit d.val

def control (d : Distance) (q b : Bool) : Bool × Bool :=
  let v := b ^^ sign d q
  if direct d q then (v,false) else (true,v)

def wires (x : Row) (r : Int) : Bool × Bool := (x (r+1) || x (r+2),x (r+1))

theorem delay_lt (d : Distance) (q : Bool) : 8≤delay d q ∧ delay d q<18 := by
  decide +revert +kernel

/-- Each address can be selected in exactly one steering state. -/
theorem swap (d : Distance) (q : Bool) : direct d (!q)=(!direct d q) := by
  decide +revert

private def span (q : Bool) (s : Nat) : Nat :=
  if q then min 19 (38-2*s) else
  match s with
  | 9 => 18
  | 10 => 17
  | 11 => 15
  | 12 => 13
  | 13 => 12
  | 14 => 11
  | 15 => 9
  | 16 => 8
  | 17 => 7
  | _ => 19

private theorem fits (q : Bool) (d : Distance) (s : Fin 18) (hs : s.val≤delay d q) :
    19-d.val≤span q s.val ∧ span q s.val+2*s.val≤16+width q+7 := by
  decide +revert +kernel

private def slice (q b : Bool) (s u : Nat) :=
  Packet.evolve (source q b u) s % 2^(span q s)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
private theorem stable (q b : Bool) (u : Fin 128) (s : Fin 18) :
    slice q b s.val u.val=slice q b s.val 0 := by
  cases q <;> cases b <;> decide +revert +kernel

private def mask (d : Distance) (q b : Bool) (s : Nat) : Bool × Bool :=
  let z := slice q b s 0
  let a := z.testBit (17-d.val)
  (a || z.testBit (18-d.val),a)

private theorem op (d : Distance) (q b : Bool) :
    mask d q b (delay d q)=control d q b := by decide +revert +kernel

private theorem prior (d : Distance) (q b : Bool) (s : Fin 18) (hs : s.val<delay d q) :
    mask d q b s.val=mask d q false s.val := by
  cases q <;> cases b <;> decide +revert +kernel

variable {x : Row} {r j : Int} {q b : Bool} {t : Nat} {d : Distance}

private theorem input (h : Drive x r t j q b) (eq : r=j-↑d.val) (s : Nat) (hs : s≤delay d q) :
    wires (moving x s) r=mask d q b s := by
  obtain ⟨z,a,e⟩ := h
  obtain ⟨u,w⟩ := a.capture
  have lt : s<18 := Nat.lt_of_le_of_lt hs (delay_lt d q).2
  obtain ⟨lower,upper⟩ := fits q d ⟨s,lt⟩ hs
  dsimp only at lower upper
  have get (i : Nat) (hi : i<19-d.val) (gt : r<j-16+↑i) :
      (slice q b s 0).testBit i=moving x s (j-16+↑i) := by
    have k : i<span q s := by omega
    have p := stable q b u ⟨s,lt⟩
    dsimp only at p
    rw [←p,slice,Nat.testBit_mod_two_pow,decide_eq_true k,Bool.true_and,w.after s upper _ k,
      above e _ _ gt,moving,show j-16+↑s+↑i=j-16+↑i+↑s by omega]
  have p := get (17-d.val) (by omega) (by omega)
  have a := get (18-d.val) (by omega) (by omega)
  rw [show j-16+↑(17-d.val:Nat)=r+1 by omega] at p
  rw [show j-16+↑(18-d.val:Nat)=r+2 by omega] at a
  rw [wires,mask]
  simp only [p,a]

theorem Drive.arrive (h : Drive x r t j q b) (e : r=j-↑d.val) :
    wires (moving x (delay d q)) r=control d q b := by
  rw [input h e _ (Nat.le_refl _),op]

theorem Match.incoming {y : Row} (h : Match x y r t j q b) (e : r=j-↑d.val)
    (s : Nat) (hs : s<delay d q) :
    wires (moving x s) r=wires (moving y s) r := by
  have lt := Nat.lt_trans hs (delay_lt d q).2
  rw [input h.first e _ (Nat.le_of_lt hs),input h.other e _ (Nat.le_of_lt hs)]
  exact (prior d q b ⟨s,lt⟩ hs).trans (prior d q (!b) ⟨s,lt⟩ hs).symm

end Rule30.Quick.Seven.Library.Courier
