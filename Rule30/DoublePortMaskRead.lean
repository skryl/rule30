import Rule30.DoublePortMaskState

/-!
The phase and the table select one of the first nine rows for
reading C. The address is always the same ray. The choice of row
uses neither signed operand and does not change the evolution.
-/
namespace Rule30.Double.Mask
open Ruler Rotor.Front.Pair.Compass
open Switch (Strip)
open Four (sweep)

/-- Test both settings of B, taking C even. -/
private def matchesAt (a : Fin 16) (f t : Bool) (d : Nat) :=
  (!(sweep 1 (Port.mk a false f).code d).testBit 0) &&
  (!(sweep 1 (Port.mk a true (f ^^ t)).code d).testBit 0)

private def offset (a : Fin 16) (f t : Bool) :=
  ((List.range 9).find? (matchesAt a f t)).getD 9

def delay (m : Table) (a : Fin 16) := offset a (bias m a) (twist m)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem calibrated : ∀ (a : Fin 16) (f t : Bool),
    offset a f t≤8 ∧ ∀ p q : Bool,
    (sweep 1 (Port.mk a p (q ^^ f ^^ (t && p))).code (offset a f t)).testBit 0=q := by
  decide +kernel

theorem delay_short (m : Table) (a : Fin 16) : delay m a≤8 :=
  (calibrated a (bias m a) (twist m)).1

theorem observe (m : Table) (s : State) :
    (sweep 1 (code m s) (delay m s.a)).testBit 0=s.q :=
  (calibrated s.a (bias m s.a) (twist m)).2 s.p s.q

theorem same_residues {m : Table} {s r : State} :
    code m s=code m r ↔ s.a=r.a ∧ s.p=r.p ∧ s.q=r.q := by
  constructor
  · intro h
    have a := a_of_code h
    exact ⟨a,by rw [← (read m s).2,h,(read m r).2],
      by rw [← observe m s,h,a,observe]⟩
  rintro ⟨a,b,c⟩
  simp only [code,port,adjust,State.port,a,b,c]

variable {x : Row} {j : Int}

theorem digits (m : Table) (s : State) (h : Strip x j (code m s)) :
    x (j+10)=s.a.val.testBit 0 ∧
    x (j+7)=s.a.val.testBit 1 ∧
    frame x 19 (j+4)=s.a.val.testBit 2 ∧
    frame x 10 (j+2)=s.a.val.testBit 3 := by
  obtain ⟨a,b,c,d,_⟩ := (port m s).taps
  exact ⟨(h 10).trans a,(h 7).trans b,(h.after 19 4).trans c,(h.after 10 2).trans d⟩

theorem command (m : Table) (s : State) (h : Strip x j (code m s)) :
    x (j+1)=s.p ∧ frame x (delay m s.a) j=s.q ∧ frame x 63 (j+1)=s.p ∧
    (frame x 63 (j+2) || frame x 63 (j+3))=decide (s.a≠0) ∧
    frame x 64 (j+1)=(step m s).p ∧
    frame x (64+delay m (State.down s.a)) j=(step m s).q ∧
    Strip (frame x 64) j (code m (step m s)) := by
  obtain ⟨b,_,_,g⟩ := (port m s).gate
  have a := h.after 63
  have r : Strip (frame x 64) j (code m (step m s)) := by
    rw [← code_step]
    exact h.after 64
  refine ⟨(h 1).trans (read m s).2,?_,(a 1).trans b,?_,
    (r 1).trans (read m (step m s)).2,?_,r⟩
  · simpa only [Int.natCast_zero,Int.add_zero] using
      (h.after (delay m s.a) 0).trans (observe m s)
  · exact (congr (congrArg Bool.or (a 2)) (a 3)).trans g
  rw [add]
  simpa only [Int.natCast_zero,Int.add_zero] using
    (r.after (delay m (step m s).a) 0).trans (observe m (step m s))

/-- Which phases permit a one-cell B comparison while holding C fixed? -/
def direct (m : Table) (a : Fin 16) := Port.direct a ^^ twist m

theorem other_b (m : Table) (s : State) :
    code m {s with b := s.b+1} =
      code m s ^^^ (if direct m s.a then 2 else 3) := by
  have p : ({s with b := s.b+1} : State).p=(!s.p) := by
    by_cases h : s.b%2=1 <;> simp [State.p,h] <;> omega
  change (Port.mk s.a ({s with b := s.b+1} : State).p
    (s.q ^^ bias m s.a ^^ (twist m && ({s with b := s.b+1} : State).p))).code=_
  rw [p]
  exact (show ∀ (a : Fin 16) (p q f t : Bool),
    (Port.mk a (!p) (q ^^ f ^^ (t && !p))).code=
    (Port.mk a p (q ^^ f ^^ (t && p))).code ^^^
      (if Port.direct a ^^ t then 2 else 3) by decide +kernel)
    s.a s.p s.q (bias m s.a) (twist m)

theorem direct_write (m : Table) (s : State) (h : Strip x j (code m s))
    (e : direct m s.a=true) :
    let y := Switch.flip x (j+1)
    frame y (delay m s.a) j=frame x (delay m s.a) j ∧
    frame y (64+delay m (State.down s.a)) j=
      (!frame x (64+delay m (State.down s.a)) j) := by
  let r := {s with b := s.b+1}
  have y : Strip (Switch.flip x (j+1)) j (code m r) := by
    rw [show code m r=code m s ^^^ (2^1:Nat) by rw [other_b m s,if_pos e]]
    intro i
    rw [Switch.flip,Nat.testBit_xor,Nat.testBit_two_pow,h]
    by_cases hi : i=1
    · subst i; simp
    simp [hi,Ne.symm hi,show j+↑i≠j+1 by omega]
  have b : r.p=(!s.p) := by
    by_cases t : s.b%2=1 <;> simp [r,State.p,t] <;> omega
  have c : (step m r).q=(!(step m s).q) := by
    rw [q_step,q_step,b]
    change (s.q ^^ ((!s.p) ^^ m s.a))=(!(s.q ^^ (s.p ^^ m s.a)))
    cases s.q <;> cases s.p <;> cases m s.a <;> rfl
  obtain ⟨_,u,_,_,_,v,_⟩ := command m s h
  obtain ⟨_,u',_,_,_,v',_⟩ := command m r y
  exact ⟨u'.trans u.symm,v'.trans (c.trans (congrArg Bool.not v.symm))⟩

end Rule30.Double.Mask
