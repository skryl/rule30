import Rule30.WatchHeadCanalDilationRaw

/-! Literal register and operand sites are the same for all mode
words. The complete edited row is also identical, so permanent
silence transfers with an integer number of pulse cycles. -/
namespace Rule30.SparseTag.Square.Dilation
open Cable.Duplex (Response valid act Pair Program)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Rotor.Front.Pair.Compass.Queue.Flare.Column.Heartbeat (pulse)
open Cable.Dual.Guard (Silent)
open Pivot (domain)
set_option maxRecDepth 4500

def board (n : Nat) (xs w : Bits) (k : Nat) := run (physical n xs w) (contact n xs+9*k)
def cell (n b k : Nat) := point n b-7*↑k
def operand (n b k : Nat) (j : Bool) := Cable.Duplex.site (cell n b k) j
def edited (n : Nat) (xs w : Bits) (k : Nat) (j : Bool) :=
  flipCell (board n xs w k) (operand n xs.length k j)
def count (n b : Nat) := Bars.count n (base b)
def valueAt (n b : Nat) (w : Bits) := Bars.valueAt n (base b) w
def trials (n b : Nat) (w : Bits) := Bars.trials n (base b) w

variable (n : Nat) (xs : Bits) {w : Bits} {ps qs : Program} {p : Pair} {k : Nat}

theorem sameBoard :
    board n xs w k=Bars.board n (base xs.length) w k := by
  rw [board,run_add,←sample,sampled,Bars.board,run_add];rfl

theorem sameSite :
    cell n xs.length k=Bars.cell n (base xs.length).length k := by
  rw [(baseCount _).1];rfl

theorem sameEdit (j : Bool) :
    edited n xs w k j=Bars.edited n (base xs.length) w k j := by
  rw [edited,operand,sameBoard,sameSite];rfl

theorem align {y : Row} (j : Nat) (h : Silent y (Bars.contact n (base xs.length)+j)) :
    Silent y (contact n xs+j) := by
  have g := headTime n xs
  have d : 11∣offset n xs := Nat.dvd_mul_left_of_dvd (cycles n xs) _
  obtain ⟨r,e⟩ := d
  refine ⟨h.1,h.2.1,fun i => ?_⟩
  rw [h.2.2 i,pulse,pulse,show (Bars.contact n (base xs.length)+j+i)%11=
    (contact n xs+j+i)%11 by omega]

theorem matchResponse {y : Row} {u : Bool} (j : Nat)
    (h : Response y (Bars.contact n (base xs.length)+j) u) : Response y (contact n xs+j) u :=
  ⟨h.1,h.2.1,fun e => align n xs _ (h.2.2 e)⟩

theorem observe (u : domain n w) (d : trials n xs.length w=ps++p::qs) (s : ps.length=k) :
    let m := cell n xs.length k
    let z := board n xs w k
    Cable.Duplex.read z m=p ∧ z m=(valueAt n xs.length w && valid ps) ∧ run z 9 (m-7)=act p (z m) := by
  rw [sameBoard,sameSite]
  exact Bars.observe n _ u d s

theorem replace (u : domain n w) (d : trials n xs.length w=ps++p::qs) (s : ps.length=k) (j : Bool) :
    Response (edited n xs w k j) (contact n xs+9*k)
      (valueAt n xs.length w && valid (ps++Cable.Duplex.change p j::qs)) := by
  rw [sameEdit]
  exact matchResponse n xs _ (Bars.replace n _ u d s j)

theorem essential (l : k<count n xs.length) (j : Bool) :
    Silent (edited n xs (intact n) k j) (contact n xs+9*k) := by
  rw [sameEdit]
  exact align n xs _ (Bars.essential n _ l j)

variable (i : Nat) (z : Bool) (h : i<n)
include h

theorem veto :
    let m := cell n xs.length (i+1)
    let y := board n xs (defect n i z) (i+1)
    Cable.Duplex.read y m=(false,true) ∧ y m=valueAt n xs.length (defect n i z) ∧
    run y 9 (m-7)=false := by
  rw [sameBoard,sameSite]
  exact Bars.veto n _ i z h

theorem rescue (j : Bool) :
    Response (edited n xs (defect n i z) (i+1) j) (contact n xs+9*(i+1))
      (valueAt n xs.length (defect n i z)) := by
  rw [sameEdit]
  exact matchResponse n xs _ (Bars.rescue n _ i z h j)

theorem elsewhere (l : k<count n xs.length) (a : k≠i+1) (j : Bool) :
    Silent (edited n xs (defect n i z) k j) (contact n xs+9*k) := by
  rw [sameEdit]
  exact align n xs _ (Bars.elsewhere n _ i z h l a j)

end Rule30.SparseTag.Square.Dilation
