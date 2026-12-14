import Rule30.WatchHeadSplitLatch
import Rule30.Packet

/-!
A lap signal returned through the header 111111 selects between two
independent sites. On every lap one changes and the other is retained.
The selected result is used in a subsequent gate. Only the sites
at or above the five registers are prescribed.
-/
namespace Rule30.HeadBalances
open Ruler (frame)
open Packet (Has evolve)

structure Bits where
  q : Bool
  a : Bool
  b : Bool
  u : Bool
  w : Bool
  deriving DecidableEq

def Bits.word (v : Bits) :=
  0x7e0000 + 16*v.q.toNat + 8*v.a.toNat + 4*v.b.toNat + 2*v.u.toNat + v.w.toNat

def branch (q a b : Bool) := q || (a == b)
def gate (q a b u : Bool) := if q then a || b else !(u ^^ (a && b))

def Bits.step (v : Bits) : Bits :=
  ⟨!v.q,v.a ^^ !v.q,v.b ^^ v.q,v.u ^^ branch v.q v.a v.b,
    v.w ^^ gate v.q v.a v.b v.u⟩

def Wire (x : Row) (n : Nat) := ∀ i : Nat, n.testBit i = x (-17+i)
def Port (x : Row) (v : Bits) := Wire x v.word

variable {x : Row} {n : Nat} {v : Bits}

theorem Wire.after (h : Wire x n) (t : Nat) : Wire (frame x t) (evolve n t) := by
  intro i
  have u : Has x (-17) (i+1+2*t) n := fun i _ => h i
  rw [u.after (m:=i+1) t (Nat.le_refl _) _ (by omega),frame]
  congr 1
  omega

theorem Wire.reset (h : Wire x n) (p : Bool) :
    Wire (HeadSplit.put x (-13) p) ((n ^^^ (n &&& 16)) ||| 16*p.toNat) := by
  intro i
  rw [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and,h,HeadSplit.put]
  by_cases u : i=4
  · subst i
    cases p <;> simp [show (16:Nat).testBit 4=true by decide]
  have a : (16:Nat).testBit i=false := by
    rw [show 16=2^4 by decide,Nat.testBit_two_pow]
    simp [Ne.symm u]
  cases p <;> simp [a,show -(17:Int)+i≠ -13 by omega]

theorem Port.read (h : Port x v) :
    x (-13)=v.q ∧ x (-14)=v.a ∧ x (-15)=v.b ∧ x (-16)=v.u ∧ x (-17)=v.w := by
  have u : v.word.testBit 4=v.q ∧ v.word.testBit 3=v.a ∧ v.word.testBit 2=v.b ∧
      v.word.testBit 1=v.u ∧ v.word.testBit 0=v.w := by
    clear h
    rcases v with ⟨q,a,b,u,w⟩
    revert q a b u w
    decide +kernel
  exact ⟨(h 4).symm.trans u.1,(h 3).symm.trans u.2.1,(h 2).symm.trans u.2.2.1,
    (h 1).symm.trans u.2.2.2.1,(h 0).symm.trans u.2.2.2.2⟩

theorem Port.header (h : Port x v) {i : Int} (hi : -13<i) :
    x i=HeadSplit.header 4 15 i := by
  have a : v.word.testBit (i+17).toNat = x i := by
    simpa only [show -17+↑(i+17).toNat=i by omega] using h (i+17).toNat
  rw [←a]
  by_cases b : i<6
  · have w : ∀ q a b u w : Bool, ∀ j : Fin 18,
        (Bits.word ⟨q,a,b,u,w⟩).testBit (j.val+5) =
          HeadSplit.header 4 15 (-12+j.val) := by decide +kernel
    have f := w v.q v.a v.b v.u v.w ⟨(i+12).toNat,by omega⟩
    dsimp only at f
    rwa [show (i+12).toNat+5=(i+17).toNat by omega,
      show -12+↑(i+12).toNat=i by omega] at f
  have sm : v.word < 2^23 := by
    clear a h
    rcases v with ⟨q,a,b,u,w⟩
    revert q a b u w
    decide +kernel
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le sm
      (Nat.pow_le_pow_right (by decide) (by omega))),HeadSplit.above _ _ _ (by omega)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private theorem check (v : Bits) : evolve v.word 512 = v.step.word := by
  rcases v with ⟨q,a,b,u,w⟩
  decide +revert +kernel

theorem Port.step (h : Port x v) : Port (frame x 512) v.step := by
  rw [Port,←check]
  exact Wire.after h _

def chain (v : Bits) : Nat → Bits
  | 0 => v
  | m+1 => (chain v m).step

theorem Port.repeat (h : Port x v) (m : Nat) : Port (frame x (512*m)) (chain v m) := by
  induction m with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact h
  | succ m ih => rw [Nat.mul_succ,Ruler.add,chain];exact ih.step

theorem Bits.recover (v : Bits) :
    v.step.step.q=v.q ∧ v.step.step.a=(!v.a) ∧ v.step.step.b=(!v.b) ∧
    v.step.step.u=(v.u ^^ v.q ^^ v.a ^^ v.b) ∧
    v.step.step.w=(v.w ^^ v.u ^^ (if v.q then v.b else v.a)) := by
  rcases v with ⟨q,a,b,u,w⟩
  decide +revert +kernel

end Rule30.HeadBalances
