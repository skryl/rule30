import Rule30.TrackSpoolBellClock

/-!
A counterfactual check, separate from the ordinary alarm theorem.
Replace one generated parity sample. Every earlier tick at site 0
stays identical. The arrival tick changes precisely if the sample
changes. The effect depends on the rest of the computation as well
as on the stored parity.
-/
namespace Rule30.TrackSpool.Bell
open HiddenTile.Ivy.Fifo (Word)
open Second (span time)
set_option Elab.async false
set_option maxHeartbeats 1900000

def alter (x : Row) (s : Nat) (i : Int) (b : Bool) := Window.setAt (run x s) (i+s) b
def changed (x : Row) (s : Nat) (i : Int) (b : Bool) (t : Nat) :=
  if t<s then run x t else run (alter x s i b) (t-s)
def check (y : Nat → Row) (t : Nat) := y t 0=false ∧ y (t+1) 0=false
def patch (r e v : Nat) (bs : Word) :=
  changed (start r v bs) (time e) (ray (position r v bs.length) r bs.length)
def toggle (r e v : Nat) (bs : Word) :=
  patch r e v bs (!Cross.raw (start r v bs) (time e) (ray (position r v bs.length) r bs.length))

variable {x : Row} {s t : Nat} {i : Int} {bs : Word} {r e v : Nat}

theorem behind (x : Row) (s : Nat) (i : Int) (b : Bool) (t : Nat) (h : i+↑t<0) :
    changed x s i b t 0=run x t 0 := by
  rw [changed]
  split
  · rfl
  have g (j : Int) (l : i+s<j) : alter x s i b j=run x s j := by
    rw [alter,Window.setAt,if_neg (by omega)]
  rw [Window.downstream g _ _ (by omega),←run_add,show s+(t-s)=t by omega]

theorem contact (x : Row) (b : Bool) (a : s≤t) (h : i+↑t=0) :
    (changed x s i b t 0 ^^ run x t 0)=(b ^^ Cross.raw x s i) := by
  have g (j : Int) (l : i+s<j) (u : j≤i+s+2*↑(t-s:Nat)) :
      alter x s i b j=run x s j := by
    rw [alter,Window.setAt,if_neg (by omega)]
  have p := Lanes.leading g (t-s) (Int.le_refl _)
  rw [show i+↑s+↑(t-s:Nat)=0 by omega,←run_add,show s+(t-s)=t by omega,
    show alter x s i b (i+↑s)=b by rw [alter,Window.setAt,if_pos rfl]] at p
  rw [changed,if_neg (by omega)]
  exact p

theorem insensitive (r e v : Nat) (bs : Word) (b : Bool) (t : Nat) (a : t<due v) :
    patch r e v bs b t 0=run (start r v bs) t 0 :=
  behind _ _ _ _ _ (by have := placed r v bs.length;omega)

theorem sensitive (ne : bs≠[]) (a : 0<r) (h : span r*bs.length≤e) (l : e≤v) (b : Bool) :
    (patch r e v bs b (due v) 0 ^^ decide (bs.count false=0))=
      (b ^^ decide (bs.count false%2=1)) := by
  have w : time e≤due v := by
    have g : 2^e≤2^v := Nat.pow_le_pow_right (by decide) l
    unfold due time;omega
  have k := contact (start r v bs) b w (placed r v bs.length)
  rw [(arrive ne a (Nat.le_trans h l)).2] at k
  have y : Cross.raw (start r v bs) (time e) (ray (position r v bs.length) r bs.length)=
      decide (bs.count false%2=1) := parity _ ne a h
  rw [y] at k
  exact k

theorem control (ne : bs≠[]) (a : 0<r) (h : span r*bs.length≤e) (l : e≤v) (b : Bool) :
    check (patch r e v bs b) (time v+18) ↔
      (b ^^ decide (bs.count false%2=1))=decide (bs.count false=0) := by
  rw [check,insensitive _ _ _ _ _ _ (by unfold due;omega),(arrive ne a (Nat.le_trans h l)).1]
  have g := sensitive ne a h l b
  rw [←g]
  change (false=false ∧ patch r e v bs b (due v) 0=false) ↔ _
  cases patch r e v bs b (due v) 0 <;> cases decide (bs.count false=0) <;> decide

theorem reversal (ne : bs≠[]) (a : 0<r) (h : span r*bs.length≤e) (l : e≤v) :
    check (toggle r e v bs) (time v+18) ↔ ¬low (start r v bs) (time v+18) := by
  have y : Cross.raw (start r v bs) (time e) (ray (position r v bs.length) r bs.length)=
      decide (bs.count false%2=1) := parity _ ne a h
  rw [toggle,y,control ne a h l,atTime ne a (Nat.le_trans h l)]
  by_cases z : bs.count false=0
  · rw [z];decide
  rw [decide_eq_false z]
  apply iff_of_false
  · cases decide (bs.count false%2=1) <;> decide
  omega

end Rule30.TrackSpool.Bell
