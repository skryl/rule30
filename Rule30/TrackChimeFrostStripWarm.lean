import Rule30.TrackChimeFrostStripAgree

/-! The radius-seventeen decoder needs only a finite simultaneous
startup. The same seventeen ticks fill a shift register of actual
raw site samples. No replayed binary evolution is required. -/
namespace Rule30.TrackChime.Frost.Strip
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

abbrev Window := Fin 35 → Bool
abbrev History := Fin 17 → Bool
def empty : Window := fun _ => false
def clearHistory : History := fun _ => false
def extend (v : Window) : Row := fun i => v ⟨(i+17).toNat%35,by omega⟩

def slide (a b c : Row) : Window := fun j =>
  let i := (j.val:Int)-17
  if i<0 then a (i+1) else if i=0 then b i else c (i-1)

theorem sliding (a b c : Row) (i : Int) (g : -17≤i) (h : i≤17) :
    extend (slide a b c) i=
      if i<0 then a (i+1) else if i=0 then b i else c (i-1) := by
  simp only [extend,slide,show (((i+17).toNat%35:Nat):Int)-17=i by omega]

def view (t : Nat) (v : Window) (b : Bool) : Row :=
  if t=0 then fun _ => b else extend v

def snapshot (x : Row) : Nat → Int → Window
  | 0,_ => empty
  | t+1,i =>
    slide (view t (snapshot x t (i-1)) (run x t (i-1)))
      (view t (snapshot x t i) (run x t i))
      (view t (snapshot x t (i+1)) (run x t (i+1)))

theorem gathered (x : Row) (t : Nat) (h : t≤17) (i j : Int) (a : -↑t≤j) (b : j≤↑t) :
    view t (snapshot x t i) (run x t i) j=x (i+j) := by
  induction t generalizing i j with
  | zero =>
    rw [show j=0 by omega,Int.add_zero]
    rfl
  | succ t ih =>
    rw [view,if_neg (by omega),snapshot,sliding _ _ _ _ (by omega) (by omega)]
    split
    · rw [ih (by omega) _ _ (by omega) (by omega),show i-1+(j+1)=i+j by omega]
    split
    · rw [ih (by omega) _ _ (by omega) (by omega)]
    rw [ih (by omega) _ _ (by omega) (by omega),show i+1+(j-1)=i+j by omega]

theorem localCode (p : CTS.Program) (x : Row) (i : Int) :
    code p (extend (snapshot x 17 i))=decodeAt p x i :=
  radius _ _ _ (fun j a b => gathered x 17 (by decide) i j (by omega) (by omega))

def push (v : History) (b : Bool) : History := fun j =>
  if j.val=0 then b else v ⟨j.val-1,by omega⟩

def history (x : Row) : Nat → Int → History
  | 0,_ => clearHistory
  | t+1,i => push (history x t i) (run x t i)

theorem directSample (x : Row) (i : Int) (t d : Nat) (h : d<17) :
    history x (t+d+1) i ⟨d,h⟩=run x t i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [history,push]
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    exact ih (by omega)

theorem lag (x : Row) (i : Int) (t : Nat) :
    history x (t+17) i 16=run x t i := directSample x i t 16 (by decide)

end Rule30.TrackChime.Frost.Strip
