import Rule30.CompassBellCrestTempoPulse

namespace Rule30.HiddenTile.Difference.Pivot.Tempo
open Restart (Bits)
open Five (Q paint Prepared move word execute duration)
open Five.Tail (Before field period back)

def site (k : Nat) : Int := 7+6*↑k

def base (i : Int) : Bool :=
  if i< -13288 then field (-13288-8238) i
  else if i<0 then stamp.testBit (i+13288).toNat
  else (124:Nat).testBit i.toNat

set_option exponentiation.threshold 25000 in
theorem read (i : Nat) (hi : i<12238) :
    stamp.testBit i=period.testBit ((8238+i)%12238) := by
  have l : (Five.Tail.twice >>> 8238)%2^12238<2^12238 := Nat.mod_lt _ (Nat.pow_pos (by decide))
  rw [stamp,Nat.testBit_two_pow_mul_add _ l,if_pos hi,Nat.testBit_mod_two_pow,
    decide_eq_true hi,Bool.true_and,Nat.testBit_shiftRight,Five.Tail.read _ (by omega)]

theorem stock : West base 0 := by
  refine ⟨?_,?_⟩
  · intro i hi
    rw [base,if_neg (by omega),if_pos (by omega),show (0-13288+↑i+13288:Int).toNat=i by omega]
  intro i hi
  by_cases a : i< -13288
  · rw [base,base,if_pos (by omega),if_pos (by omega),field,field,
      show (i-12238-(-13288-8238))%12238=(i-(-13288-8238))%12238 by omega]
  by_cases b : i< -1050
  · rw [base,base,if_pos (by omega),if_neg a,if_pos (by omega),field,read _ (by omega),
      show ((i-12238-(-13288-8238))%12238).toNat=(8238+(i+13288).toNat)%12238 by omega]
  rw [base,base,if_neg (by omega),if_pos (by omega),if_neg a,if_pos (by omega),
    overlap _ (by omega),show 12238+(i-12238+13288).toNat=(i+13288).toNat by omega]

def chain : Bits → Row
  | [] => base
  | b::bs => paint (site (b::bs).length) b (chain bs)

def board (q : Q) (bs : Bits) : Row := fun i =>
  if i<site bs.length then chain bs i else (Five.word q).testBit (i-site bs.length).toNat

def Ready (x : Row) (q : Q) (bs : Bits) :=
  Strip x (site bs.length) 5 (Five.word q) ∧ ∀i<site bs.length,x i=chain bs i

variable {x : Row} {q : Q} {bs : Bits} {b : Bool}

theorem built (q : Q) (bs : Bits) : Ready (board q bs) q bs := by
  refine ⟨?_,fun _ hi => if_pos hi⟩
  intro i hi
  rw [board,if_neg (by omega),show (site bs.length+↑i-site bs.length).toNat=i by omega]

theorem Ready.next (p : Ready x q (b::bs)) : Ready (run x 13) (move b q) bs := by
  have h := Prepared.next (show Prepared x (site (b::bs).length) q b (chain bs) from p)
  rw [show site (b::bs).length-6=site bs.length by unfold site;rw [List.length_cons];omega] at h
  exact h

theorem Ready.west (p : Ready x q bs) :
    Before x (6*↑bs.length-13288-8238) (-13288-1690*↑bs.length) := by
  induction bs generalizing x q with
  | nil =>
    intro i hi
    simp only [List.length_nil,Int.natCast_zero,Int.mul_zero,Int.zero_sub,Int.sub_zero] at hi ⊢
    rw [p.2 i (by unfold site;omega),chain,base,if_pos hi]
  | cons b bs ih =>
    have h := back (ih p.next)
    rw [show (6:Int)*↑(b::bs).length-13288-8238=6*↑bs.length-13288-8238+6 by
      rw [List.length_cons];omega,
      show -13288-1690*↑(b::bs).length= -13288-1690*↑bs.length-1690 by
        rw [List.length_cons];omega]
    exact h

theorem Ready.release (p : Ready x q bs) :
    Ready (run x (duration bs.length)) (execute q bs) [] := by
  induction bs generalizing x q with
  | nil => exact p
  | cons b bs ih =>
    rw [execute,show duration (b::bs).length=13+duration bs.length by
      unfold duration;rw [List.length_cons];omega,run_add]
    exact ih p.next

def lead (b : Bool) : Q := if b then .a else .c

theorem Ready.active (p : Ready x (lead b) []) : Active x 0 (.start b) := by
  have l : ∀i<7,x i=base i := p.2
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    rw [l _ (by omega)];exact stock.1 _ hi
  · intro i hi
    rw [l _ (by omega),l _ (by omega)];exact stock.2 _ hi
  have r : Strip x (7-↑(7:Nat)) 7 124 := by
    intro i hi
    rw [l _ (by omega),base,if_neg (by omega),if_neg (by omega),
      show (7-↑(7:Nat)+↑i:Int).toNat=i by omega]
  have h := Pace.join r (show Strip x 7 5 (Five.word (lead b)) from p.1) (by decide)
  exact h.trim (m:=10) (q:=(Phase.start b).word) (by decide) (by cases b <;> decide)

end Rule30.HiddenTile.Difference.Pivot.Tempo
