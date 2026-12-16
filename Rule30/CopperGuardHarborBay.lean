import Rule30.CopperGuardHarborCheck

/-! A literal register at site 10, a run flag at 9, and nine
sites of changing instruction. The next register uses only the
first twenty cells even on a nonperiodic eastern half-line. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}


open Quick.Decade (row round)
namespace Bay
variable {y : Row} {z k n v : Nat} {b c : Bool} {u : Option Bool}

def live (b : Bool) := 0x173 + 512*b.toNat
def encode : Option Bool → Nat
  | some b => live b
  | none => 0x273

def Ready (x : Row) := Cap x 0 0 ∧ word x 1 9=0x173
def Stopped (x : Row) := Cap x 0 0 ∧ word x 1 10=0x273
def operand (x : Row) := word x 11 9
def command (r : Nat) (b : Bool) : Option Bool :=
  let v := Quick.Decade.next (live b + 1024*r)
  if v.testBit 8 then some (v.testBit 9) else none

theorem join (x : Row) (i : Int) (n m : Nat) :
    word x i (n+m)=word x i n+2^n*word x (i+↑n) m := by
  induction n generalizing i with
  | zero => simp [word]
  | succ n ih =>
    rw [Nat.succ_add,word,ih,word,Nat.pow_succ,Nat.mul_right_comm,
      show i+1+↑n=i+↑(n+1:Nat) by omega]
    omega

theorem cone (h : ∀j≤(k:Int),x j=y j) (t : Nat) :
    ∀j≤(k:Int)-↑t,run x t j=run y t j := by
  induction t with
  | zero => exact fun j l => h j (by omega)
  | succ t ih =>
    intro j l
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem forward (h : Cap x 0 0) (m : word x 1 20=z) (v : z%4=3) :
    word (run x 10) 1 10=Quick.Decade.next z%1024 := by
  have f : ∀j≤(↑(20:Nat):Int),x j=row z j := by
    intro j l
    by_cases r : j≤0
    · rw [h _ r,(load v).1 _ r]
    obtain ⟨i,rfl⟩ : ∃i : Nat,j=1+↑i := ⟨(j-1).toNat,by omega⟩
    rw [←word_bit x 1 (show i<20 by omega),m,row,Quick.Decade.east]
  have d : word (run x 10) 1 10=word (run (row z) 10) 1 10 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases r : j<10
    · rw [word_bit _ _ r,word_bit _ _ r]
      exact cone f 10 _ (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
      (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
      (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [d,show 10=10*1 by decide,Quick.Decade.full (valid v),pack]
  rfl

theorem register : word x 1 10=live b ↔ word x 1 9=0x173 ∧ x 10=b := by
  rw [show 10=9+1 by decide,join]
  have e := short x 1 9
  change word x 1 9+512*word x 10 1=live b ↔ _
  rw [show word x 10 1=(x 10).toNat by simp [word]]
  cases b <;> cases g : x 10 <;> simp [live,g] <;> omega

theorem Ready.literal (h : Ready x) : word x 1 10=live (x 10) :=
  register.mpr ⟨h.2,rfl⟩

theorem front (h : word x 1 10=encode u) : plate x 0=19 := by
  change word x 1 5=19
  rw [show 10=5+5 by decide,join] at h
  have m := short x 1 5
  cases u with
  | none => simp [encode] at h;omega
  | some b => cases b <;> simp [encode,live] at h <;> omega

theorem Ready.boot (h : Ready x) : Boot x :=
  ⟨h.1,by rw [front (u:=some _) h.literal]⟩

theorem Stopped.boot (h : Stopped x) : Boot x :=
  ⟨h.1,by rw [front (u:=none) h.2]⟩

end Bay

end Rule30.Copper.GuardHarbor
