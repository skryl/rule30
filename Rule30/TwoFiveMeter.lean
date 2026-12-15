import Rule30.TwoFiveReceiver

/-!
An eleven-tick stationary turn. The last eleven cells on the left
are enough to protect the entire future controller. On its right
the raw cell at zero takes the AND of a new test and its own
negation. The nine sites of the test are read afresh each time.
-/
namespace Rule30.Two.Feedback.Five.Meter
open Packet Plan.Packed Routing Routing.Op

def cmd : Op := ⟨11,11,681,10⟩

private def stable (x y : Nat) : Nat → Bool
  | 0 => agree 2 x y
  | k+1 => agree 2 x y && stable (update 1 x) (update 1 y) k

set_option maxHeartbeats 5000000 in
private theorem tests (b : Fin 2048) : stable (join 1 11 681 b.val) 681 10=true := by
  decide +revert +kernel

private theorem shift (z : Nat) : update 1 (z >>> 9)=update 1 z >>> 9 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [update,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]
  congr 3 <;> omega

private theorem at_bit {x y n : Nat} (h : agree n x y=true) {i : Nat} (u : i<n) :
    x.testBit i=y.testBit i := by
  have e := congrArg (fun z => Nat.testBit z i) (beq_iff_eq.mp h)
  simpa [Nat.testBit_and,u] using e

private theorem chain {x y n : Nat} (h : agree 9 x y=true)
    (e : stable (x >>> 9) (y >>> 9) n=true) : agree 11 (evolve x n) (evolve y n)=true := by
  induction n generalizing x y with
  | zero =>
    rw [evolve,evolve]
    apply Wall.agrees
    intro i hi
    by_cases u : i<9
    · exact at_bit h u
    have a := at_bit (n:=2) e (i:=i-9) (by omega)
    rwa [Nat.testBit_shiftRight,Nat.testBit_shiftRight,show 9+(i-9)=i by omega] at a
  | succ n ih =>
    rw [stable,Bool.and_eq_true,shift,shift] at e
    rw [evolve,evolve]
    apply ih _ e.2
    apply Wall.agrees
    have same (j : Nat) (hj : j<11) : x.testBit j=y.testBit j := by
      by_cases u : j<9
      · exact at_bit h u
      have a := at_bit e.1 (i:=j-9) (by omega)
      rwa [Nat.testBit_shiftRight,Nat.testBit_shiftRight,show 9+(j-9)=j by omega] at a
    intro i hi
    simp only [update,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]
    rw [same i (by omega),same (1+i) (by omega),same (2*1+i) (by omega)]

theorem safe : cmd.Safe := by
  refine ⟨by decide,by decide,?_⟩
  intro a b
  change agree 11 (evolve (join 1 9 a.val (join 1 11 681 b.val)) 10)
    (evolve (join 1 9 a.val 681) 10)=true
  apply chain
  · apply Wall.agrees
    intro i hi
    have e (v : Nat) : (join 1 9 a.val v).testBit i=a.val.testBit i := by
      simpa only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] using
        (join_left (L:=1) (x:=a.val) (y:=v) (j:=0) (by decide) hi)
    rw [e,e]
  have u (v : Nat) : join 1 9 a.val v >>> 9=v := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight]
    simpa only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero,Nat.add_sub_cancel_left] using
      (join_right (L:=1) (n:=9) (x:=a.val) (y:=v) (j:=0) (i:=9+i) (by omega))
  rw [u,u]
  exact tests b

def test (w : Nat) := (evolve (join 1 11 681 (w <<< 1)) 11).testBit 0
def field (x : Row) := pack (fun i => x (1+i)) 9
def sense (x : Row) := test (field x)

set_option maxHeartbeats 5000000 in
private theorem values (b : Bool) (v : Fin 512) (e : Fin 4) :
    (evolve (join 1 11 681 (join 1 1 b.toNat (join 1 9 v.val e.val))) 11).testBit 0=
      ((!b) && test v.val) := by
  decide +revert +kernel

theorem one {x y : Row} (h : LeftEq x (cmd.load y)) :
    LeftEq (run x 11) y ∧ run x 11 0=((!x 0) && sense x) := by
  obtain ⟨a,p⟩ := readied safe h
  constructor
  · intro i hi
    have e := p i hi
    change run x 11 (i+11-11)=_ at e
    rwa [show i+11-11=i by omega] at e
  have w : Has x (-11) 11 681 := a
  have b : Has x 0 1 (x 0).toNat := by
    intro i hi
    rw [show i=0 by omega,Int.natCast_zero,Int.zero_add]
    cases x 0 <;> rfl
  have v : Has x 1 9 (field x) := by
    intro i hi
    simp [field,pack_bit,hi]
  have e : Has x 10 2 (pack (fun i => x (10+i)) 2) := by
    intro i hi
    simp [pack_bit,hi]
  have z := (w.append (b.append (v.append e))).after (m:=1) 11 (by decide) 0 (by decide)
  exact z.symm.trans (values (x 0) ⟨field x,pack_lt _ _⟩ ⟨_,pack_lt (fun i => x (10+i)) 2⟩)

def load : Nat → Row → Row
  | 0,y => y
  | k+1,y => cmd.load (load k y)

def attach (q r : Row) : Row := fun i => if i<0 then q i else r i

/-- The entire right subsystem, independent of the unread program. -/
def step (x : Row) : Row := run (attach (cmd.load (fun _ => false)) x) 11

def series : Nat → Row → Row
  | 0,x => x
  | k+1,x => step (series k x)

end Rule30.Two.Feedback.Five.Meter
