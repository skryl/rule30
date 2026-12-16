import Rule30.CopperGuardHarborPortResult

/-! A finite witness for a first internal deviation. The
terminal six-bit value is retained, allowing a separate proof of
the exact time and location of the first marker. -/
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


def sample (z : Nat) := (z>>>47)%64
def visit (z : Nat) : Nat → Nat
  | 0 => sample z
  | k+1 => if lag (sample z)=21 then
      visit (Quick.Decade.next (Quick.Decade.next z)) k else 64

theorem raw (z : Nat) : data (row z)=sample z := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [sample,show 64=2^6 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases q : j<6
  · rw [data,word_bit _ _ q,row,show (48:Int)+↑j=1+↑(47+j:Nat) by omega,
      Quick.Decade.east,decide_eq_true q,Bool.true_and]
  rw [decide_eq_false q,Bool.false_and]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short (row z) 48 6)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem checked {z : Nat} (h : Quick.Ready z) (e : visit z k<64) :
    Passes (row z) k ∧ data (trial (row z) k)=visit z k := by
  induction k generalizing z with
  | zero => exact ⟨fun _ r => by omega,raw z⟩
  | succ k ih =>
    rw [visit] at e ⊢
    split at e
    next s =>
      have a := Quick.Decade.ready (Quick.Decade.ready h)
      obtain ⟨u,v⟩ := ih a e
      have r (i : Nat) : trial (row z) (i+1)=
          trial (row (Quick.Decade.next (Quick.Decade.next z))) i := by
        rw [trial,trial,show 20*(i+1)=10+10+20*i by omega,run_add,run_add,
          Quick.Decade.pass h,Quick.Decade.pass (Quick.Decade.ready h)]
      rw [if_pos s,r]
      refine ⟨?_,v⟩
      intro j l
      cases j with
      | zero =>
        change lag (data (row z))=21
        rwa [raw]
      | succ j => rw [r]; exact u _ (by omega)
    omega

def Certificate (z k q : Nat) :=
  z%2^47=core ∧ lag (sample z)≠1 ∧ visit z k=q ∧ q<64 ∧ lag q≠21

instance (z k q : Nat) : Decidable (Certificate z k q) := by
  unfold Certificate
  infer_instance

theorem verify {z q : Nat} (h : Certificate z k q) :
    Fault (row z) k ∧ first (row z) (20*k+lag q) := by
  obtain ⟨r,m,e,l,f⟩ := h
  have u : z%4=3 := by unfold core at r;omega
  have y := begin (load u).1 (by rw [pack,r])
  have c : row z 48=false := by
    rw [←raw] at m
    have v : ∀n : Fin 64,lag n.val≠1 → n.val.testBit 0=false := by decide +kernel
    have a := v ⟨data (row z),short _ 48 6⟩ m
    simpa only [data,word_bit _ _ (by decide : 0<6),Int.natCast_zero,Int.add_zero] using a
  obtain ⟨a,b⟩ := checked (valid u) (show visit z k<64 by omega)
  rw [e] at b
  have g : Fault (row z) k := ⟨a,by rwa [hold,b]⟩
  refine ⟨g,?_⟩
  have w := g.first y c
  rwa [date,b] at w


end Port

end Rule30.Copper.GuardHarbor
