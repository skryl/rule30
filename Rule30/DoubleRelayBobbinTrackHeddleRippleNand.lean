import Rule30.DoubleRelayBobbinTrackHeddleRippleRetry
import Rule30.DoubleRelayBobbinTrackHeddleSettleSharp

/-! Two independent adjacent digits. The raw port presents the first
and then the complement of the second. All positive NAND outputs produce
the same train. The negative case remains silent forever. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Ripple
open Center.Reverse (word short)
open Switch (Cell)
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 1900

open Packet

theorem packed {x : Row} {q w : Nat} (p : Has x 2 w q) :
    word x 2 w=q%2^w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases l : i<w
  · rw [Center.word_bit _ _ l,decide_eq_true l,Bool.true_and,p i l]
  rw [decide_eq_false l,Bool.false_and]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (short ..) (Nat.pow_le_pow_right (by decide) (by omega)))

theorem guarded {x : Row} {q : Nat} (h : Ready x) (p : Has x 2 15 q)
    (l : q%2^15=0x997a/4) : Guard x := by
  refine ⟨h,?_⟩
  change word x 0 17 ∈ [0x997a]
  rw [word,word.eq_2,show (0+1:Int)=1 by decide,
    show (1+1:Int)=2 by decide,h.2.2.1,h.2.2.2,packed p,l]
  decide

def frame (a b : Bool) := 0x2018997a/4 + a.toNat*2^15 + b.toNat*2^16
def adjacent (east : Row) (a b : Bool) := Settle.patch 45 (frame a b) east

theorem digits (east : Row) (a b : Bool) (i : Int) :
    adjacent east a b i =
      if i=17 then a else if i=18 then b else adjacent east false false i := by
  by_cases l : 2≤i ∧ i<47
  · have f : ∀a b : Bool,∀j : Fin 45,(frame a b).testBit j.val =
        if j.val=15 then a else if j.val=16 then b else (frame false false).testBit j.val := by
      decide +kernel
    simp only [adjacent,Settle.patch,install,if_neg (by omega : ¬i< -3),
      if_neg (by omega : ¬i<2),if_pos (by omega : i<2+↑(45:Nat))]
    simpa only [show (i-2).toNat=15 ↔ i=17 by omega,show (i-2).toNat=16 ↔ i=18 by omega]
      using f a b ⟨(i-2).toNat,by omega⟩
  rw [if_neg (by omega),if_neg (by omega)]
  by_cases k : i<2
  · simp [adjacent,Settle.patch,install,k]
  simp [adjacent,Settle.patch,install,show ¬i<47 by omega]

theorem inputs (east : Row) (a b : Bool) :
    let x := adjacent east a b
    Guard x ∧ run x 2 17=a ∧ run x 8 17= !b ∧ fired x= !(a && b) := by
  obtain ⟨h,p⟩ := Settle.launched 45 (frame a b) east
  have e := pair h (q:=frame a b) (fun i l => p i (by omega))
  have t : ∀a b : Bool,(frame a b)%2^15=0x997a/4 ∧
      aBit (frame a b)=a ∧ bBit (frame a b)= !b := by decide +kernel
  obtain ⟨lt,aa,bb⟩ := t a b
  refine ⟨guarded h (q:=frame a b) (fun i l => p i (by omega)) lt,
    e.1.trans aa,e.2.trans bb,?_⟩
  rw [fired,adjacent,e.1,e.2,aa,bb]
  cases a <;> cases b <;> rfl

theorem dormant (east : Row) : Hold.Safe (run (adjacent east true true) 11) false := by
  obtain ⟨h,p⟩ := Settle.launched 45 (frame true true) east
  have r := h.returning 1
  have q := Link.advance h (n:=34) p
  refine ⟨r,?_⟩
  change word (run (Settle.patch 45 (frame true true) east) (11*1)) 0 36 ∈ Hold.field false 0
  rw [word,word.eq_2,show (0+1:Int)=1 by decide,
    show (1+1:Int)=2 by decide,r.2.2.1,r.2.2.2,show 11*1=11 by decide,packed q]
  decide +kernel

theorem nand (east : Row) (a b : Bool) (t : Nat) :
    Hold.hit (sample (adjacent east a b)) t ↔ (!(a && b))=true ∧ 33≤t ∧ t%11=0 := by
  obtain ⟨h,_,_,p⟩ := inputs east a b
  by_cases e : (!(a && b))=true
  · have s : First (adjacent east a b) 0 := ⟨fun i l => by omega,p.trans e⟩
    simpa only [e,true_and,show 11*(0+3)=33 by decide] using h.alarm s t
  have l : a=true ∧ b=true := by cases a <;> cases b <;> simp_all
  obtain ⟨rfl,rfl⟩ := l
  have s : ∀i,fired (visit (adjacent east true true) i)=false := by
    intro i
    refine (h.silent (n:=i+1)).mpr ?_ i (by omega)
    intro k _
    cases k with
    | zero => exact h.low.1
    | succ k =>
      have w := (dormant east).trace (11*k)
      rw [sample,←run_add,Hold.out,show 11*k%11=0 by omega,
        show 11+11*k=11*(k+1) by omega] at w
      exact w
  exact iff_of_false (h.permanent s t).2 (fun g => e g.1)

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Ripple
