import Rule30.BobbinRelayRailTwentyThreeParallelRipplePeriod

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One bare 20-cell period restores each inverse phase, independently
of the preceding scan state. A list of k arbitrary digits therefore
still uses one fixed exterior after at most 260 k cells.
-/

namespace Ripple
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

def locks (w z : Nat) (q : Carry) : Prop :=
  (∀ p : Carry, Shadow.Control.carry p w.testBit 20=q) ∧
  (∀ i : Fin 20,send q w.testBit i.val=z.testBit i.val)

instance (w z : Nat) (q : Carry) : Decidable (locks w z q) := by
  unfold locks
  have finite (f : Carry → Prop) [DecidablePred f] : Decidable (∀ q, f q) :=
    decidable_of_iff (f cold ∧ f warm ∧ f hot) (by
      constructor
      · intro h q;cases q
        · exact h.1
        · exact h.2.1
        · exact h.2.2
      · intro h;exact ⟨h _,h _,h _⟩)
  letI : Decidable (∀ p,Shadow.Control.carry p w.testBit 20=q) := finite _
  infer_instance

variable {x : Tape} {n w z : Nat} {q : Carry}

theorem same (w : Nat) (i : Nat) (h : i<20) : wave w i=w.testBit i := by
  simp only [wave,Stage.periodic,Nat.mod_eq_of_lt h]

theorem reset (h : locks w z q) (p : Carry) :
    Shadow.Control.carry p (wave w) 20=q := (sameCarry (same w) p).trans (h.1 p)

theorem skip (w : Nat) : drop (wave w) 20=wave w := by
  conv => lhs;rw [copies,Rec.tail]

theorem phase (h : locks w z q) : send q (wave w)=wave z := by
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases l : i<20
    · have t := sameCarry (l:=i+1) (fun j e => same w j (by omega)) q
      exact (congrArg Carry.bit t).trans ((h.2 ⟨i,l⟩).trans (same z _ l).symm)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 20≤i)
    rw [send,Nat.add_assoc,Race.Guard.Stable.compose,reset h,skip]
    exact (ih j (by omega)).trans (congrFun (skip z) j).symm

theorem consume (h : locks w z q) (d : drop x n=wave w) (p : Carry) :
    drop (send p x) (n+20)=wave z := by
  funext i
  rw [drop,send,show n+20+i+1=n+(20+(i+1)) by omega,Race.Guard.Stable.compose,d,
    Race.Guard.Stable.compose,reset h,skip]
  exact congrFun (phase h) i

def wheel (i : Nat) : Nat × Carry := match i%12 with
  | 0 => (0xf8ba8,cold) | 1 => (0x27658,hot) | 2 => (0xe11c7,hot)
  | 3 => (0x9ef3c,warm) | 4 => (0x694d3,cold) | 5 => (0x16c2d,hot)
  | 6 => (0xea3e2,hot) | 7 => (0x9609d,warm) | 8 => (0x71f84,hot)
  | 9 => (0xcf27b,cold) | 10 => (0x34da5,cold) | _ => (0xb45b,hot)

theorem transition (i : Nat) : locks (wheel i).1 (wheel (i+1)).1 (wheel i).2 := by
  have t (j : Fin 12) : locks (wheel j.val).1 (wheel (j.val+1)).1 (wheel j.val).2 := by
    decide +revert +kernel
  have a := t ⟨i%12,by omega⟩
  simp only [wheel,Nat.mod_mod,show (i%12+1)%12=(i+1)%12 by omega] at a
  exact a

theorem clear {k : Nat} (d : drop x n=wave (wheel k).1) (u : Trace) :
    drop (Repeat.unscan u x) (n+20*u.length)=wave (wheel (k+u.length)).1 := by
  induction u generalizing n x k with
  | nil => simpa [Repeat.unscan] using d
  | cons p u ih =>
    rw [Repeat.unscan,List.length_cons,show n+20*(u.length+1)=n+20+20*u.length by omega,
      show k+(u.length+1)=k+1+u.length by omega]
    exact ih (consume (transition k) d p)

theorem clean (d : drop x n=tail) :
    drop (Repeat.unscan history x) (n+240)=tail := clear (k:=0) d history

theorem exterior (p : Program) : drop (compile p tail) (260*p.length)=tail := by
  induction p with
  | nil =>
    funext i
    rw [drop,List.length_nil,Nat.mul_zero,Nat.zero_add,compile]
  | cons u p ih =>
    rcases u with ⟨a,b⟩
    rw [compile,load,List.length_cons,show 260*(p.length+1)=20+(260*p.length+240) by omega,
      Rec.split,Rec.tail]
    exact clean ih

end Ripple

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
