import Rule30.TrackSpoolSpill

/-! A common capacity schedule. The first 32 additional X bits and
first 48 additional Y bits have individually assigned physical marks.
Only the suffix beyond them uses the untouched periodic stock. -/
namespace Rule30.TrackSpool.Window
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Frame
set_option Elab.async false

def spare (x : Row) (j : Int) (i : Nat) := fill x j (60+i)
def pair1 (p : Nat → Bool) (w : Bool × Bool × Bool × Bool) : Word :=
  let (b,_,_,a) := w
  trim [a,p 1,p 2,p 3,p 4,p 5,p 6,p 7] ++
    trim [p 8,b,p 10,p 11,p 12,p 13,p 14,p 15]
def pair2 (p : Nat → Bool) (w : Bool × Bool × Bool × Bool) : Word :=
  let (_,a,b,_) := w
  trim [a,p 17,p 18,p 19,p 20,p 21,p 22,p 23] ++
    trim [p 24,b,p 26,p 27,p 28,p 29,p 30,p 31]

def xTape (x : Row) (j : Int) (n : Nat) :=
  let a := extraX x j
  let p := spare x j
  append (readX x j (min n 1))
    ((if n<2 then [] else pair1 p a) ++
      ((if n<3 then [] else pair2 p a) ++ tail x (j+500) false (n-3)))
def yTape (x : Row) (j : Int) (n : Nat) :=
  let a := extraY x j
  let p := spare x j
  append (readY x j 0)
    ((if n=0 then [] else (yHead p true a).tape) ++ tail x (j+250) true (n-1))

theorem translate {x : Row} {j : Int} {y : Bool} (h : Stock x j y) (k : Int)
    (l : 0≤k) (e : k%5=0) : Stock x (j+k) y := by
  intro i a
  rw [Int.add_assoc,h _ (by omega),value,value]
  apply decide_eq_decide.mpr
  omega

theorem clean {x : Row} {j : Int} {y : Bool} (h : Stock x j y) : spare x j=blank := by
  funext i
  rw [spare,vacant h];rfl

theorem smallX (x : Row) (j : Int) (n : Nat) (l : n≤1) : xTape x j n=readX x j n := by
  simp only [xTape,Nat.min_eq_left l,if_pos (show n<2 by omega),if_pos (show n<3 by omega),
    show n-3=0 by omega,List.nil_append,show tail x (j+500) false 0=[] from rfl,append,
    List.append_nil]

theorem smallY (x : Row) (j : Int) : yTape x j 0=readY x j 0 := by
  simp only [yTape,↓reduceIte,show 0-1=0 by decide,List.nil_append,
    show tail x (j+250) true 0=[] from rfl,append,List.append_nil]

theorem fullX {x : Row} {j : Int} (g : Stock x j false)
    (h : extraX x j=allX true) (n : Nat) : xTape x j n=readX x j n := by
  match n with
  | 0 | 1 => exact smallX _ _ _ (by decide)
  | k+2 =>
    simp only [xTape,h,clean g,stockTail (translate g 500 (by decide) (by decide)),
      show min (k+2) 1=1 by omega,if_neg (show ¬k+2<2 by omega),readX,stockTail g,
      show pair1 blank (allX true)=block false from rfl,
      show pair2 blank (allX true)=block false from rfl,
      show xHead (fill x j) (k+2) (xSites x j)=xHead (fill x j) 1 (xSites x j) from rfl,
      show (1:Nat)-1=0 from rfl,show many (block false) 0=[] from rfl,append,List.append_nil]
    cases k <;> rfl

theorem fullY {x : Row} {j : Int} (g : Stock x j true)
    (h : extraY x j=allY true) (n : Nat) : yTape x j n=readY x j n := by
  match n with
  | 0 => exact smallY x j
  | k+1 =>
    simp only [yTape,h,clean g,stockTail (translate g 250 (by decide) (by decide)),
      if_neg (show ¬k+1=0 by omega),readY,stockTail g,
      show (yHead blank true (allY true)).tape=block true from rfl,
      show many (block true) 0=[] from rfl,append,List.append_nil]
    rfl

theorem lastX (z : Int) :
    xTape (result z again) (origin z again+250) 3=readX (result z again) (origin z again+250) 1 := by
  have g : Stock (result z again) (origin z again+250) false := by rw [←natural];apply replayStock
  simp only [xTape,xOccupancy,occupied,clean g,show min 3 1=1 by decide,if_neg (show ¬3<2 by decide),
    if_neg (show ¬3<3 by decide),show pair1 blank (allX false)=[] from rfl,
    show pair2 blank (allX false)=[] from rfl,show 3-3=0 by decide,
    show tail (result z again) (origin z again+250+500) false 0=[] from rfl,
    List.nil_append,append,List.append_nil]

theorem lastY (z : Int) :
    yTape (generated z again) (origin z again+367) 1=readY (generated z again) (origin z again+367) 0 := by
  simp only [yTape,yOccupancy,occupied,clean (generatedStock z again),if_neg (show ¬1=0 by decide),
    show (yHead blank true (allY false)).tape=[] from rfl,show 1-1=0 by decide,
    show tail (generated z again) (origin z again+367+250) true 0=[] from rfl,
    List.nil_append,append,List.append_nil]

end Rule30.TrackSpool.Window
