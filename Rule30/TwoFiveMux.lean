import Rule30.TwoFiveGateTap

/-!
Restore the stationary multiplexer under a two-cell boundary
condition. Appending the two solid cells on the left permits a
fully shielded 13-site command. It gives back two fixed cells on
the right of the next controller at the next 11-tick strobe.
-/
namespace Rule30.Two.Feedback.Five.Mux
open Packet Plan.Packed Routing Routing.Op

def cmd : Op := ⟨11,13,4835,11⟩

def stable (x y : Nat) : Nat → Bool
  | 0 => true
  | k+1 => (agree 2 x y || (x.testBit 0 && y.testBit 0)) &&
      stable (update 1 x) (update 1 y) k

set_option maxHeartbeats 4000000 in
private theorem tests (b : Fin 512) : stable (join 1 13 4835 b.val) 4835 11=true := by
  decide +revert +kernel

theorem shift (z : Nat) : update 1 (z >>> 9)=update 1 z >>> 9 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [update,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]
  congr 3 <;> omega

private theorem at_bit {x y n : Nat} (h : agree n x y=true) {i : Nat} (u : i<n) :
    x.testBit i=y.testBit i := by
  have e := congrArg (fun z => Nat.testBit z i) (beq_iff_eq.mp h)
  simpa [Nat.testBit_and,u] using e

theorem chain {x y n : Nat} (h : agree 9 x y=true)
    (e : stable (x >>> 9) (y >>> 9) n=true) : agree 9 (evolve x n) (evolve y n)=true := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih =>
    rw [stable,Bool.and_eq_true,shift,shift] at e
    rw [evolve,evolve]
    apply ih _ e.2
    apply Wall.agrees
    intro i hi
    simp only [update,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]
    rw [at_bit h hi]
    rcases Bool.or_eq_true_iff.mp e.1 with a|a
    · have same (j : Nat) (hj : j<11) : x.testBit j=y.testBit j := by
        by_cases u : j<9
        · exact at_bit h u
        have k := at_bit a (i:=j-9) (by omega)
        rwa [Nat.testBit_shiftRight,Nat.testBit_shiftRight,show 9+(j-9)=j by omega] at k
      rw [same (1+i) (by omega),same (2*1+i) (by omega)]
    rw [Bool.and_eq_true,Nat.testBit_shiftRight,Nat.testBit_shiftRight] at a
    rcases Nat.lt_or_eq_of_le (show i≤8 by omega) with b|b
    · by_cases c : i<7
      · rw [at_bit h (i:=1+i) (by omega),at_bit h (i:=2*1+i) (by omega)]
      rw [show i=7 by omega]
      change (_ ^^ (_ || x.testBit (9+0)))=(_ ^^ (_ || y.testBit (9+0)))
      simp [a]
    rw [b]
    change (_ ^^ (x.testBit (9+0) || _))=(_ ^^ (y.testBit (9+0) || _))
    simp [a]

theorem safe : cmd.Safe := by
  refine ⟨by decide,by decide,?_⟩
  intro a b
  change agree 9 (evolve (join 1 9 a.val (join 1 13 4835 b.val)) 11)
    (evolve (join 1 9 a.val 4835) 11)=true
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

def Pair (y : Row) := y (-2)=false ∧ y (-1)=true
def rewind (y : Row) := cmd.load (fun i => y (i-2))

private theorem cells (b : Fin 2048) :
    agree 2 (evolve (join 1 13 4835 b.val) 11) 2=true := by
  decide +revert +kernel

theorem entry {x y : Row} (h : LeftEq x (rewind y)) :
    Pair x ∧ Has x (-11) 11 1208 := by
  have a : Has x (-13) 13 4835 := (readied safe h).1
  have e := (show Has x (-13) (2+11) (join 1 2 3 1208) from a).split.2
  exact ⟨⟨(a 11 (by decide)).symm,(a 12 (by decide)).symm⟩,e⟩

theorem advance {x y : Row} (h : LeftEq x (rewind y)) (e : Pair y) :
    LeftEq (run x 11) y := by
  obtain ⟨p,l⟩ := readied safe h
  have a : Has x (-13) 13 4835 := p
  have b : Has x 0 11 (pack (fun i => x (0+i)) 11) := by
    intro i hi
    simp [pack_bit,hi]
  have c := ((a.append b).after (m:=2) 11 (by decide)).replace
    (m:=2) (b:=2) (by decide) (cells ⟨_,pack_lt (fun i => x (0+i)) 11⟩)
  intro i hi
  by_cases f : i< -2
  · have t := l (i+2) (by omega)
    change run x 11 (i+2+11-13)=y (i+2-2) at t
    rwa [show i+2+11-13=i by omega,show i+2-2=i by omega] at t
  rcases (show i= -2 ∨ i= -1 by omega) with rfl|rfl
  · exact (c 0 (by decide)).symm.trans e.1.symm
  exact (c 1 (by decide)).symm.trans e.2.symm

def load : Nat → Row → Row
  | 0,y => y
  | n+1,y => rewind (load n y)

theorem pair {y : Row} (h : Pair y) (n : Nat) : Pair (load n y) := by
  cases n with
  | zero => exact h
  | succ n => exact (entry (x:=load (n+1) y) (y:=load n y) (fun _ _ => rfl)).1

end Rule30.Two.Feedback.Five.Mux
