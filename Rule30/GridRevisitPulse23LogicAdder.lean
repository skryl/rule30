import Rule30.GridRevisitPulse23LogicRun

/-!
Ordinary Rule 30 computes two successive updates on the same ray. First
it flips the parity exactly when both fresh bits are set. The next tick
uses that result and its two neighbors to write the sum bit. A second
part of the same tile gives adjacent carry and sum cells at tick 14.
-/
namespace Rule30.Grid.Revisit.Pulse23
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Logic

def sum (a b s : Bool) := s ^^ a ^^ b
def high (a b s : Bool) := (s && a) || (s && b) || (a && b)

variable {v : List Op} {b : Bool} {i m : Nat}

theorem step (x : Tape) (t n : Nat) :
    raw x (t+1) (n+2)=(raw x t (n+2) ^^ (raw x t (n+1) || raw x t n)) := by
  unfold raw
  rw [Rule30.run,Rule30.step]
  rw [show (↑(t+1:Nat)-↑(n+2:Nat)-1:Int)=↑t-↑(n+2:Nat) by omega,
    show (↑(t+1:Nat)-↑(n+2:Nat)+1:Int)=↑t-↑n by omega,
    show (↑(t+1:Nat)-↑(n+2:Nat):Int)=↑t-↑(n+1:Nat) by omega]
  rfl

theorem wires (l : Legal v b.toNat) (p q : Bank.Data) (e : i<m) :
    let read := fun t d => raw (input b v p q) (stamp b v m+t) (lane v i+d)
    read 0 201=(!p i) ∧ read 0 202=(!q i) ∧ read 0 203=(!odd (value v b.toNat)) ∧
    (read 1 201 || read 1 202)=(p i || q i) := by
  dsimp only
  rw [sample l p q e 0 201 (by decide) (by decide),
    sample l p q e 0 202 (by decide) (by decide),
    sample l p q e 0 203 (by decide) (by decide),
    sample l p q e 1 201 (by decide) (by decide),
    sample l p q e 1 202 (by decide) (by decide)]
  generalize p i=a
  generalize q i=c
  generalize odd (value v b.toNat)=s
  revert a c s;decide +kernel

theorem chain (l : Legal v b.toNat) (p q : Bank.Data) (e : i<m) :
    let read := fun t => raw (input b v p q) (stamp b v m+t) (lane v i+203)
    let s := odd (value v b.toNat)
    read 1=(s ^^ (p i && q i)) ∧ read 2=sum (p i) (q i) s := by
  obtain ⟨a,c,d,u⟩ := wires l p q e
  dsimp only at *
  have first := step (input b v p q) (stamp b v m) (lane v i+201)
  change raw _ _ (lane v i+203)=(raw _ _ (lane v i+203) ^^
    (raw _ _ (lane v i+202) || raw _ _ (lane v i+201))) at first
  rw [Nat.add_zero] at a c d
  rw [d,c,a] at first
  have second := step (input b v p q) (stamp b v m+1) (lane v i+201)
  change raw _ (stamp b v m+2) (lane v i+203)=(raw _ _ (lane v i+203) ^^
    (raw _ _ (lane v i+202) || raw _ _ (lane v i+201))) at second
  rw [Bool.or_comm,u,first] at second
  rw [first,second]
  generalize p i=x
  generalize q i=y
  generalize odd (value v b.toNat)=z
  revert x y z;decide +kernel

theorem adder (l : Legal v b.toNat) (p q : Bank.Data) (e : i<m) :
    let read := fun d => raw (input b v p q) (stamp b v m+14) (lane v i+d)
    let s := odd (value v b.toNat)
    read 141=high (p i) (q i) s ∧ read 142=sum (p i) (q i) s ∧
      2*(read 141).toNat+(read 142).toNat=(p i).toNat+(q i).toNat+s.toNat := by
  dsimp only
  rw [sample l p q e 14 141 (by decide) (by decide),
    sample l p q e 14 142 (by decide) (by decide)]
  generalize p i=a
  generalize q i=c
  generalize odd (value v b.toNat)=s
  revert a c s;decide +kernel

end Logic

end Rule30.Grid.Revisit.Pulse23
