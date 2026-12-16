import Rule30.CopperGuardHarborPortFollow

/-! There is also a single-word sensor three sites farther west.
Eleven sites suffice to certify its exact trace through either
kind of internal failure. -/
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
namespace Port
variable {y : Row} {v k i : Nat}

namespace Single

variable {b : Bool}


def left (p : Nat) := (0x2febe:Nat).testBit p
def normal (p : Nat) := (0x20b2a:Nat).testBit (p%20)
def finish (b : Bool) := if b then 20 else 8
def tone (b : Bool) (t : Nat) := (if b then 0x2ab2a else (0x2a:Nat)).testBit t

def Rim (x : Row) (p : Nat) := ∀i<44,x i=picture p i

private theorem fill : ∀j : Fin 20,
    let u := Quick.Decade.word (round reference (j.val/10)) Quick.Decade.cycle (j.val%10)
    u.testBit 42=left j.val ∧ u.testBit 43=normal j.val := by decide +kernel

theorem base (t : Nat) (l : t<20) :
    picture t 43=left t ∧ picture t 44=normal t := by
  have y : picture t=packed (ground (t%10))
      (Quick.Decade.word (round reference (t/10)) Quick.Decade.cycle (t%10)) := by
    have e := Quick.Decade.phase (valid (by decide : reference%4=3)) (t/10) (t%10) (by omega)
    rwa [show 10*(t/10)+t%10=t by omega] at e
  rw [y,show (43:Int)=1+↑(42:Nat) by decide,show (44:Int)=1+↑(43:Nat) by decide,
    Quick.Decade.east,Quick.Decade.east]
  exact fill ⟨t,l⟩

theorem limit (b : Bool) : 8≤finish b ∧ finish b≤20 := by cases b <;> decide

private theorem allowed : ∀b : Bool,∀i : Fin 20,i.val<finish b → left i.val=false →
    tone b i.val=normal i.val := by decide +kernel

theorem Rim.next (v : Rim x p) (u : p<finish b) (r : x 44=tone b p) :
    Rim (step x) (p+1) := by
  have l := Nat.lt_of_lt_of_le u (limit b).2
  intro j w
  rw [show picture (p+1)=step (picture p) by rfl,step,step,v _ (by omega),v _ w]
  by_cases y : j=43
  · subst j
    rw [(base p l).1,show (43:Int)+1=44 by decide,r,(base p l).2]
    cases q : left p
    · rw [allowed b ⟨p,l⟩ u q]
    simp [localRule]
  rw [v _ (by omega)]

def mask (v : Bool) := Center.Masks.repeatBlock 2 (if v then 2 else 1) 10
def path (b : Bool) : Nat → Nat → Nat
  | p,0 => mask (tone b p)
  | p,n+1 => mask (tone b p) &&& pre 11 (left p) (path b (p+1) n)

theorem check (v : Bool) (x : Row) (h : (mask v).testBit (word x 44 11)=true) :
    x 44=v := by
  have q : word x 44 11<2048 := short ..
  rw [mask,Center.Masks.repeat_bit,decide_eq_true q,Bool.true_and] at h
  have k : (word x 44 11).testBit 0=x 44 := by
    rw [word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero]
  rw [←k,Nat.testBit_zero]
  have e : word x 44 11%2=0 ∨ word x 44 11%2=1 := by omega
  rcases e with e|e <;> rw [e] at h ⊢ <;> cases v <;> first | rfl | cases h

theorem sound (w : Rim x p) (u : p+d=finish b)
    (r : (path b p d).testBit (word x 44 11)=true) :
    ∀i≤d,run x i 44=tone b (p+i) := by
  induction d generalizing x p with
  | zero =>
    intro j l
    rw [show j=0 by omega,Nat.add_zero]
    exact check _ _ r
  | succ d ih =>
    rw [path,Nat.testBit_and,Bool.and_eq_true] at r
    have h := check _ _ r.1
    intro j l
    cases j with
    | zero => exact h
    | succ j =>
      have e := r.2
      have y : x 43=left p := (w _ (by decide)).trans
        (base _ (by have := limit b;omega)).1
      rw [←y] at e
      have s := ih (w.next (by omega) h) (by omega) (pre_step x 43 11 _ e) j (by omega)
      rw [Nat.add_comm j 1,run_add,show p+(1+j)=p+1+j by omega]
      exact s


end Single

end Port

end Rule30.Copper.GuardHarbor
