import Rule30.LampStopCarrier29Rim

/-! Compose open trit checks in short groups so the kernel need only reduce one group at a time. -/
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

open Field.Pair.Prime (Cut parts)

theorem combineParts {i j k : Trace} {a b x : Nat} {s : List Cut} (l : 2≤a)
    (h : parts i j s a x=true) (t : ∃q, parts j k q b (x/2^a)=true) :
    ∃q, parts i k q (a+b) x=true := by
  induction s generalizing i a x with
  | nil =>
    obtain ⟨q,d⟩ := t
    refine ⟨(a-2,j)::q,?_⟩
    rw [parts,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [parts,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨by omega,h.2⟩,?_⟩
    rw [show a-2+2=a by omega,show a+b-a=b by omega]
    exact d
  | cons c v ih =>
    obtain ⟨m,e⟩ := c
    rw [parts,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    have g {r : Trace} {u : List Cut} {a y : Nat} (h : parts r j u a y=true) : 2≤a := by
      cases u with
      | nil => rw [parts,Bool.and_eq_true,decide_eq_true_eq] at h;exact h.1
      | cons c u =>
        obtain ⟨p,v⟩ := c
        rw [parts,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
        omega
    obtain ⟨q,r⟩ := ih (g h.2) h.2 (by
      rw [Nat.div_div_eq_div_mul,←Nat.pow_add,show m+2+(a-(m+2))=a by omega]
      exact t)
    refine ⟨(m,e)::q,?_⟩
    rw [parts,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨by omega,h.1.2⟩,by rw [show a+b-(m+2)=a-(m+2)+b by omega];exact r⟩

end Rule30.LampStop.Carrier29.Rim
