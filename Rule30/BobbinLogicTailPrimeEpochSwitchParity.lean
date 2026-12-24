import Rule30.BobbinLogicTailPrimeEpochSwitchRegister

/-!
One of the four visits at each accumulated value always enables the
next gate. Its other control is the actual parity cell. Its write
therefore holds or flips according to that parity with a fixed sign.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register
open Readout

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

variable {s : Tape} {R : Nat → Nat} {i d : Nat} {u v : Nat → Bool}
variable {p q : Chain.Signs}

private theorem upper (a : Device s R (i+1) v q) (k : Nat) :
    let x := entry s i (2*k+1)
    let y := entry s i (2*k+1+2)
    y (R (i+1))=(!x (R (i+1))) ∧
    y (R (i+3))=(x (R (i+3)) ^^ (q.z ^^
      ((x (R (i+1)) ^^ q.l) && (x (R (i+2)) ^^ q.r)))) := by
  dsimp only
  rw [show 2*k+1+2=2*(k+1)+1 by omega,crossing,crossing]
  exact ⟨congrArg Prod.fst (next_pair a k),(a.2 k).2.2.2⟩

private theorem enabled (a : Device s R (i+1) v q) (t : Nat) :
    ∃r<4,∃k,t+r=2*k+1 ∧ entry s i (t+r) (R (i+1))=(!q.l) := by
  let k := t/2
  have l : t≤2*k+1 ∧ 2*k+1≤t+1 := by unfold k;omega
  by_cases h : entry s i (2*k+1) (R (i+1))=(!q.l)
  · refine ⟨2*k+1-t,by omega,k,by omega,?_⟩
    rwa [Nat.add_sub_of_le l.1]
  refine ⟨2*k+1+2-t,by omega,k+1,by omega,?_⟩
  rw [Nat.add_sub_of_le (by omega : t≤2*k+1+2),(upper a k).1]
  exact (show ∀x y : Bool,x≠(!y) → (!x)=(!y) by decide) _ _ h

private theorem raw_parity (h : Tower s d R) (a : Device s R i u p)
    {r : Nat} (l : r<4) (n : Nat) :
    let b := Readout.base s R i p+r
    entry s i (b+4*n) (R (i+2)) =
      (n.testBit 0 ^^ (p.z && entry s i b (R i))) := by
  let z := Readout.base s R i p
  have dev := shift_device h a z
  have f := first_bit dev (r+4*n)
  have small : Readout.total (shift s i z) R i p r=0 := Readout.aligned h a r l
  have c : entry s i (z+r+4*n) (R i)=entry s i (z+r) (R i) :=
    congrArg Prod.fst (lap_pair h i (z+r) n)
  rw [blocks dev,small,Nat.zero_add,Readout.low,shifted_entry,←Nat.add_assoc,c] at f
  exact (show ∀x y z : Bool,x=(y ^^ z) → y=(x ^^ z) by decide) _ _ _ f

/-- The choice of visit and both signs are independent of the count.
    The next gate receives the raw parity site as one of its two inputs. -/
theorem parity_gate (h : Tower s d R) (a : Device s R i u p)
    (b : Device s R (i+1) v q) :
    ∃r<4,∃mask sign : Bool,∀n,
      let t := Readout.base s R i p+r+4*n
      let x := entry s i t
      let y := entry s i (t+2)
      x (R (i+1))=(!q.l) ∧ x (R (i+2))=(n.testBit 0 ^^ mask) ∧
      y (R (i+3))=(x (R (i+3)) ^^ (n.testBit 0 ^^ sign)) := by
  obtain ⟨r,l,k,t,e⟩ := enabled b (Readout.base s R i p)
  let w := Readout.base s R i p+r
  let mask := p.z && entry s i w (R i)
  refine ⟨r,l,mask,mask ^^ q.r ^^ q.z,fun n => ?_⟩
  have c : entry s i (w+4*n) (R (i+1))=(!q.l) :=
    (congrArg Prod.snd (lap_pair h i w n)).trans e
  have y : entry s i (w+4*n) (R (i+2))=(n.testBit 0 ^^ mask) :=
    raw_parity h a l n
  have f := (upper b (k+2*n)).2
  rw [show 2*(k+2*n)+1=w+4*n by unfold w;omega,c,y] at f
  refine ⟨c,y,?_⟩
  exact f.trans ((show ∀w n m l r z : Bool,
    (w ^^ (z ^^ (((!l) ^^ l) && (n ^^ m ^^ r))))=(w ^^ (n ^^ (m ^^ r ^^ z)))
    by decide) _ _ _ _ _ _)

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
