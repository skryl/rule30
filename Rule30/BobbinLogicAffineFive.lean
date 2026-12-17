import Rule30.BobbinLogicQuotient

/-! Five copies have a stronger cancellation property than the
general exponent-five root law. Their descendants' next output
length is always zero modulo five, at every entering phase. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Affine
open Action (act below rep)
set_option Elab.async false

def mass (r : Digit) : Digit := if r=3 then 0 else if r=4 then 2 else 1
def jump (r : Digit) : Digit := if r=3 then 1 else 0

def totalOf (f : Digit → Digit) : Tape → Digit
  | [] => 0
  | r::w => f r + totalOf f w

theorem join (f : Digit → Digit) (w v : Tape) :
    totalOf f (w++v)=totalOf f w+totalOf f v := by
  induction w with
  | nil => exact (show ∀x : Digit,x=0+x by decide) _
  | cons a w ih =>
    rw [List.cons_append,totalOf,totalOf,ih]
    exact (show ∀x y z : Digit,x+(y+z)=x+y+z by decide) _ _ _

theorem endAt (p : Digit) (w : Tape) : (send p w).write=p+totalOf jump w := by
  induction w generalizing p with
  | nil => exact (show ∀x : Digit,x=x+0 by decide) _
  | cons r w ih =>
    rw [send.cons,totalOf]
    change (send (next p r) w).write=_
    rw [ih]
    exact (show ∀x y z : Digit,next x y+z=x+(jump y+z) by decide) _ _ _

def five (d p : Digit) (f : Digit → Digit) :=
  f p + f (p+d) + f (p+d+d) + f (p+d+d+d) + f (p+d+d+d+d)

theorem combine (p d : Digit) (f g : Digit → Digit) :
    five d p (fun q => f q+g q) = five d p f+five d p g := by
  have a (x y u v : Digit) : x+y+(u+v)=x+u+(y+v) := by decide +revert
  simp only [five]
  rw [a (f p) (g p),a _ _ (f (p+d+d)),a _ _ (f (p+d+d+d)),a _ _ (f (p+d+d+d+d))]

theorem tail (p d r : Digit) (f : Digit → Digit) :
    five d p (fun q => f (next q r)) = five d (next p r) f := by
  have a (x y z : Digit) : next (x+y) z=next x z+y := by decide +revert
  simp only [five,a]

def turnsOf (f : Digit → Digit) (w : Tape) (p : Digit) :=
  totalOf f (send p w).ones

theorem packet (p d r : Digit) :
    five d p (fun q => totalOf mass (put q r)) = 0 ∧
    five d p (fun q => totalOf jump (put q r)) = (if d=0 then 0 else mass r) := by
  decide +revert +kernel

theorem sumFive (p d : Digit) (w : Tape) :
    five d p (turnsOf mass w) = 0 ∧
    five d p (turnsOf jump w) = (if d=0 then 0 else totalOf mass w) := by
  induction w generalizing p with
  | nil => exact ⟨rfl,by split <;> rfl⟩
  | cons r w ih =>
    have f (s : Digit → Digit) : turnsOf s (r::w) =
        fun q => totalOf s (put q r)+turnsOf s w (next q r) := by
      funext q
      rw [turnsOf,send.cons,pre,join];rfl
    rw [f,f,combine,combine,tail p d r (turnsOf mass w),tail p d r (turnsOf jump w),
      (packet p d r).1,(packet p d r).2,(ih (next p r)).1,(ih (next p r)).2,totalOf]
    split <;> exact ⟨rfl,rfl⟩

theorem turnsFive (f : Digit → Digit) (p : Digit) (w : Tape) :
    totalOf f (send p (rep w 5)).ones = five (totalOf jump w) p (turnsOf f w) := by
  have a (x y z : Digit) : x+(y+z)=x+y+z := by decide +revert
  have b (x : Digit) : x+0=x := by decide +revert
  simp only [rep,send.append,endAt,pre,join,send.nil,totalOf,b,five,turnsOf,a]

theorem balanced (p : Digit) (w : Tape) :
    totalOf mass (send p (rep w 5)).ones=0 := by
  rw [turnsFive]
  exact (sumFive p _ w).1

theorem neutral (p : Digit) (w : Tape) (h : totalOf mass w=0) :
    totalOf jump (send p (rep w 5)).ones=0 := by
  rw [turnsFive,(sumFive p _ w).2,h]
  split <;> rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Affine
