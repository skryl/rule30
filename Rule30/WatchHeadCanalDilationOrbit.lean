import Rule30.WatchHeadCanalDilationTime

/-! All mode words are installed by ordinary Rule 30 evolution
of one common row for the given grid. The entire spacetime
from the head contact on is therefore common, cell for cell. -/
namespace Rule30.SparseTag.Square.Dilation
open Rotor.Front.Pair.Compass.Queue (launch)
open Pivot (domain)
set_option maxRecDepth 4500

variable (n : Nat) (xs w : Bits)

def tapIndex := 3*command n xs+1
def point (n b : Nat) := Bars.point n (5*b)
def origin (n b : Nat) (w : Bits) := Bars.physical n (base b) w
def physical := run (origin n xs.length w) (offset n xs)
def clock := image (Bars.clock n (base xs.length) w)
  (delta n xs) (order xs) (launch 0 (raw xs w))
def sample := run (physical n xs w) (contact n xs)

theorem actual : (clock n xs w).x=physical n xs w := by
  rw [clock,shifted,Bars.rate,Bars.actual];rfl

theorem period : (clock n xs w).P=rate xs := by
  change (Bars.clock n (base xs.length) w).P*2^order xs=_
  rw [Bars.rate];rfl

theorem loaded : (clock n xs w).Loaded program := header _ _ _ _ (Bars.loaded ..)

theorem initialRank : (clock n xs w).E=launch 0 (raw xs w) := rfl

theorem location :
    (clock n xs w).tap (tapIndex n xs)+↑(contact n xs)=point n xs.length := by
  have a : order xs+tapIndex n xs=Bars.tapIndex n (base xs.length) := by
    rw [tapIndex,←Nat.add_assoc,address];rfl
  rw [clock,located,a,Bars.rate,←offset,Int.add_assoc,←Int.natCast_add,headTime,
    Bars.location,(baseCount _).1];rfl

theorem sampled : sample n xs w=Bars.sample n (base xs.length) w := by
  rw [sample,physical,←run_add,headTime];rfl

theorem shared (ys : Bits) (e : xs.length=ys.length) (t : Nat) :
    run (physical n xs w) (contact n xs+t)=run (physical n ys w) (contact n ys+t) := by
  rw [run_add,run_add,←sample,←sample,sampled,sampled,e]

theorem observed (p : domain n w) :
    sample n xs w (point n xs.length)=Bars.valueAt n (base xs.length) w := by
  rw [sampled,point,←(baseCount _).1]
  exact Bars.observed n _ w p

theorem moves (p : domain n w) :
    let q := clock n xs w
    q.row (epoch n xs) (q.tap (tapIndex n xs))=Bars.valueAt n (base xs.length) w := by
  have h := observed n xs w p
  rw [←location n xs w,sample,←actual,contact,←period n xs w] at h
  exact h

end Rule30.SparseTag.Square.Dilation
