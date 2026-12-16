import Rule30.QuickDecadeLogic
import Rule30.CouplerBeat

/-! A ten-tick clock at any anchor. Only the western half is
specified. Even a nonperiodic changing eastern input is allowed. -/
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


def Cap (x : Row) (a : Int) (p : Nat) := ∀i≤a,x i=ground p (a-i).toNat
def Stable (x : Row) (a : Int) (p d : Nat) := ∀t≤d,Cap (run x t) a (p+t)
def plate (x : Row) (a : Int) := word x (a+1) 5

theorem phase {p q : Nat} (h : p%10=q%10) (j : Nat) : ground p j=ground q j := by
  simp only [ground,Quick.Decade.field,h]

theorem rhythm (p : Nat) : clock p=decide (p%10≠9) :=
  (show ∀i : Fin 10,(511:Nat).testBit i.val=decide (i.val≠9) by decide) ⟨_,by omega⟩

theorem Cap.center (h : Cap x a p) : x a=clock p := by
  rw [h _ (by omega),Int.sub_self,Int.toNat_zero,Quick.Decade.zero]

theorem Cap.next (h : Cap x a p) (u : p%10=9 → x (a+1)=false) :
    Cap (step x) a (p+1) := by
  let z := (x (a+1)).toNat
  have k (i : Int) (l : i≤a+1) : x i=packed (ground p) z (i-a) := by
    by_cases b : i≤a
    · rw [h _ b,packed,if_pos (by omega),show -(i-a)=a-i by omega]
    rw [show i=a+1 by omega,show a+1-a=1 by omega]
    change x (a+1)=z.testBit 0
    cases e : x (a+1) <;> simp [z,e]
  have b : Quick.Decade.Matches (clock p,false) z := by
    rw [Quick.Decade.Matches,rhythm]
    by_cases l : p%10=9
    · simp [l,z,u l]
    simp [l]
  have w := Quick.Decade.one (ground (p+1)) _ _ b
  rw [Quick.Decade.restore] at w
  intro i l
  calc
    step x i = step (packed (ground p) z) (i-a) := by
      rw [step,step,k _ (by omega),k _ (by omega),k _ (by omega),
        show i-1-a=i-a-1 by omega,show i+1-a=i-a+1 by omega]
    _ = _ := by rw [w,packed,if_pos (by omega),show -(i-a)=a-i by omega]

theorem Cap.stable (h : Cap x a p)
    (r : ∀i<d,(p+i)%10=9 → run x i (a+1)=false) :
    Stable x a p d := by
  intro t
  induction t with
  | zero => exact fun _ => h
  | succ t ih => exact fun l => (ih (by omega)).next (r _ l)

theorem Cap.phase {q : Nat} (h : Cap x a p) (u : p%10=q%10) : Cap x a q :=
  fun i l => (h i l).trans (GuardHarbor.phase u _)

def pull : Nat → Nat → Nat → Nat
  | _,0,s => s
  | p,d+1,s => pre 5 (clock p) (pull (p+1) d s)

theorem transfer (h : Stable x a p d) (e : (pull p d s).testBit (plate x a)=true) :
    s.testBit (plate (run x d) a)=true := by
  induction d generalizing p x with
  | zero => exact e
  | succ d ih =>
    have v : Stable (step x) a (p+1) d := by
      intro t l
      rw [show p+1+t=p+(t+1) by omega,
        show run (step x) t=run x (t+1) by rw [Nat.add_comm t 1,run_add];rfl]
      exact h _ (by omega)
    rw [pull,←(show Cap x a p from h 0 (by omega)).center] at e
    rw [Nat.add_comm d 1,run_add]
    exact ih v (pre_step x a 5 _ e)

def low : Nat := 0x55555555
def high : Nat := 0xaaaaaaaa

theorem plateFirst (x : Row) (a : Int) : (plate x a).testBit 0=x (a+1) := by
  rw [plate,word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero]

theorem masks (x : Row) (a : Int) :
    (low.testBit (plate x a)=true ↔ x (a+1)=false) ∧
    (high.testBit (plate x a)=true ↔ x (a+1)=true) := by
  have m : ∀v : Fin 32,
      (low.testBit v.val=true ↔ v.val.testBit 0=false) ∧
      (high.testBit v.val=true ↔ v.val.testBit 0=true) := by decide +kernel
  rw [←plateFirst x a]
  exact m ⟨plate x a,short x (a+1) 5⟩

end Rule30.Copper.GuardHarbor
