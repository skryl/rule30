import Rule30.CouplerFluteBand

/-! The clock west of the port is exact at all times. Each operand
may differ from every earlier one. No assumptions on remounting data. -/
namespace Rule30.Coupler.Flute
open Center.Reverse (word short crop tail)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

variable {x y : Row} {a b i j : Int} {k m n t u v : Nat}

def source (x : Row) (a : Int) (k : Nat) := count (run x (16*k)) a
def Call (x : Row) (a : Int) (k : Nat) := run x (16*k) (a+1)=true

theorem restore (h : Ready x a) : Ready (run x 16) a := by
  intro i d
  have e := reached h (by decide : 16≤16)
  by_cases w : i=a
  · rw [w,(sound e (by decide)).1,Int.sub_self]
    have r : ∀j : Fin 5,(note j.val).testBit 16=bit 0 0 := by decide +kernel
    exact r ⟨_,countBound ..⟩
  rw [e.1 _ (by omega),show (16:Nat)=0+16 by rfl,period]
  rfl

theorem ready (h : Ready x a) (k : Nat) : Ready (run x (16*k)) a := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact restore ih

theorem held (h : Ready x a) (t : Nat) (l : i<a) :
    run x t i=clock a t i := by
  have e := (reached (ready h (t/16)) (by omega : t%16≤16)).1 i l
  rw [←run_add,show 16*(t/16)+t%16=t by omega] at e
  rw [e,clock,clock]
  exact same (by omega) rfl

theorem power (h : Ready x a) (t : Nat) : run x t (a-1)=driver.testBit (t%16) := by
  rw [held h t (by omega),drive]

theorem port (h : Ready x a) (k : Nat) (e : t<16) :
    run x (16*k+t) a=(note (source x a k)).testBit t := by
  rw [run_add]
  exact (sound (reached (ready h k) (by omega : t≤16)) (by omega)).1

theorem line (h : Ready x a) (t : Nat) :
    run x t a=(note (source x a (t/16))).testBit (t%16) := by
  have e := port h (t/16) (by omega : t%16<16)
  rwa [show 16*(t/16)+t%16=t by omega] at e

theorem select (x : Row) (a : Int) (k : Nat) : source x a k=0 ↔ Call x a k := by
  rw [source,count,level,operand,word_bit _ _ (show 0<5 by decide),Int.natCast_zero,
    Int.add_zero,Call]
  split
  · exact iff_of_true rfl (by assumption)
  rename_i e
  exact iff_of_false (by repeat' first | split | decide) e

theorem range (x : Row) (a : Int) (k : Nat) : source x a k<5 := countBound ..

theorem distinct (h : Ready x a) (g : Ready y b) :
    source x a k=source y b m ↔
      ∀t<16,run x (16*k+t) a=run y (16*m+t) b := by
  constructor
  · intro e t d
    rw [port h k d,port g m d,e]
  intro d
  have u : ∀p q : Fin 5,
      (∀j : Fin 16,(note p.val).testBit j.val=(note q.val).testBit j.val) →
        p.val=q.val := by decide +kernel
  refine u ⟨_,range x a k⟩ ⟨_,range y b m⟩ ?_
  intro r
  have e := d _ r.isLt
  rwa [port h k r.isLt,port g m r.isLt] at e

end Rule30.Coupler.Flute
