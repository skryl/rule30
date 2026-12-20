import Rule30.GridRevisitVisitLogicPhase

/-!
A physical controlled gate on the next digit. At the end of the
countdown the two least significant digits of the accumulated count
control a toggle of its third digit. All eight masks below are read
at the same ray and time. A four-pulse bias supplies the complements.
-/
namespace Rule30.Grid.Revisit.Visit.Logic
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {n i j a r : Nat} {q : Phase4} {b : Bool}

def mask (q : Phase4) (b : Bool) : Nat :=
  match q.val with
  | 0 => if b then 3 else 10
  | 1 => if b then 8 else 11
  | 2 => if b then 15 else 6
  | _ => if b then 1 else 2

def high (a : Nat) := decide (4≤a%8)
def applyMask (m a : Nat) := high a ^^ m.testBit (a%4)

def lead (k : Nat) := (under.take k).reverse

theorem record (h : Both x n 0 q b a) (k : Nat) (hk : k≤19) :
    drop (steps x k) n=fillTrace (lead k) (side q b a) := by
  have f : Future x n under := h.1.mark.future
  have u := Live.split (x:=x) (n:=n) (u:=lead k) (a:=under.drop k)
    (by rw [lead,List.reverse_reverse,List.take_append_drop];exact f)
  have g : trace (steps x k) n k=lead k := by
    have p := u.1
    have l : (lead k).length=k := by
      rw [lead,List.length_reverse,List.length_take,show under.length=19 by rfl,Nat.min_eq_left hk]
    rw [l] at p
    unfold At at p
    rw [l] at p
    exact p
  rw [Repeat.before,g,h.2]

theorem entry (h : Both x n 0 q b a) (k : Nat) (hk : k≤19) :
    Six (drop (steps x k) n) (Repeat.manyBits (lead k) (chunk q b (a%8))) := by
  rw [record h _ hk]
  exact (rotate q b a).feed _

theorem digit (h : Both x n 0 q b a) :
    steps x 14 (n+5)=applyMask (mask q b) a := by
  have f : ∀q b, ∀r : Fin 8,
      (Repeat.manyBits (lead 14) (chunk q b r)).testBit 5=applyMask (mask q b) r :=
    by decide +kernel
  have e : applyMask (mask q b) (a%8)=applyMask (mask q b) a := by
    unfold applyMask high
    rw [Nat.mod_mod,show a%8%4=a%4 by omega]
  exact ((entry h 14 (by decide) 5 (by decide)).trans (f q b ⟨a%8,by omega⟩)).trans e

theorem latch (h : Both x n 0 q b a) :
    steps x 12 (n+4)=(b ^^ ((phase q a).val==1)) := by
  have e : ∀q b, (released q b).testBit 4=(b ^^ (q.val==1)) := by decide +kernel
  exact (h.exit 4 (by decide)).trans (e _ _)

theorem stored (h : Both x n 0 q b a) (d : Nat) :
    decode q b (lead 14) (drop (steps x 14) n) d=a%2^d := by
  rw [record h 14 (by decide)]
  exact Visit.read _ _ _ _ _

end Rule30.Grid.Revisit.Visit.Logic
