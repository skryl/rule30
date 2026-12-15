import Rule30.HiddenTileAlderMotion

/-! Exclude early alarms by the common temporal columns. In
the one remaining phase a hypothetical alarm would force the
wrong bit at the imminent handoff. -/
namespace Rule30.HiddenTile.Alder
open Birch (field Common)
open Ruler (frame)
set_option exponentiation.threshold 5000

def differs (j : Nat) :=
  (Reed.column j).1 ^^^ (if tag.testBit (9-j) then 2^4239-1 else 0)

def mask : Nat → Nat
  | 0 => 0
  | j+1 => mask j ||| differs j

theorem all : mask 10=2^4239-1 := by decide +kernel

theorem present (t i : Nat)
    (g : Reed.west t i=tag.testBit (9-i)) :
    (differs i).testBit (Reed.index t)=false := by
  rw [differs,Nat.testBit_xor,←Reed.west,g]
  have v : Reed.index t<4239 := by unfold Reed.index;split <;>omega
  cases tag.testBit (9-i)
  · simp
  rw [if_pos rfl,Nat.testBit_two_pow_sub_one,decide_eq_true v]
  rfl

theorem reject (t : Nat) (h : ∀ i,i<10 → Reed.west t i=tag.testBit (9-i)) : False := by
  have a (k : Nat) (l : k≤10) : (mask k).testBit (Reed.index t)=false := by
    induction k with
    | zero => simp [mask]
    | succ k ih =>
      rw [mask,Nat.testBit_or,ih (by omega),present _ _ (h k (by omega))]
      rfl
  have e := a 10 (by decide)
  rw [all,Nat.testBit_two_pow_sub_one,
    decide_eq_true (by unfold Reed.index;split <;> omega)] at e
  contradiction

theorem sameField (t i : Nat) : field t i=Reed.west t i := by
  rw [field]
  split
  · rfl
  rename_i l
  have g := (Reed.steady i ⟨(t-4225)%14,by omega⟩).1
  dsimp only at g
  rw [←g,Reed.west,Reed.west,show Reed.index (4225+(t-4225)%14)=Reed.index t by
    unfold Reed.index;split <;> omega]

variable {x : Row} {t : Nat}

theorem short (g : ∀ i : Nat,i≤4849-t → x (-1-↑i)=field t i)
    (l : t<4849) (h : detector.fires x) : t=4846 := by
  have a (i : Nat) (u : i≤4849-t) (w : i<10) : field t i=tag.testBit (9-i) := by
    rw [←g _ u,show (-1:Int)-↑i= -10+↑(9-i:Nat) by omega,fires.mp h _ (by omega)]
  by_cases m : t≤4840
  · exact (reject t (fun i s => by rw [←sameField];exact a i (by omega) s)).elim
  have r : ∀ j : Fin 8,
      (∀ i : Fin 10,i.val≤4849-(4841+j.val) →
        field (4841+j.val) i.val=tag.testBit (9-i.val)) → 4841+j.val=4846 := by
    decide +kernel
  have v := r ⟨t-4841,by omega⟩
  dsimp only at v
  rw [show 4841+(t-4841)=t by omega] at v
  exact v (fun i u => a i.val u i.isLt)

theorem clash (h : detector.fires x) : run x 3 (-5)=false := by
  have z : Strip (frame x 0) (-10) 13 tag := by rw [Ruler.origin];exact fires.mp h
  exact z.next.next.next 2 (by decide)

theorem before {w : Nat → Row}
    (g : ∀ t,t<4849 → ∀ i : Nat,i≤4849-t → w t (-1-↑i)=field t i)
    (h : w 4849 (-5)=true) (u : w 4849=run (w 4846) 3)
    (l : t<4849) : ¬detector.fires (w t) := by
  intro z
  have f := short (g t l) l z
  subst t
  rw [u,clash z] at h
  contradiction

end Rule30.HiddenTile.Alder
