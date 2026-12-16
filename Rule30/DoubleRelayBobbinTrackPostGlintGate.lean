import Rule30.DoubleRelayBobbinTrackPostGlintResult
import Rule30.DoubleBase

/-! Independent input inversions at two adjacent carrier sites. The
NAND of their indicators appears eleven ticks later. Three more
ticks place the output on a permanent lane of the unshifted carrier. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Gate
open Rule30.Double (H power)
set_option Elab.async false

def point (n : Nat) : Int := 28+28*↑n

/-- Two literal switches. Both sites normally contain ones. No
assumption is made beyond the first fourteen sites of this block
and its origin. -/
def Input (x : Row) (n : Nat) (a b : Bool) :=
  ∀j≤point n+14,x j=
    if j=point n+4 then !a else if j=point n+5 then !b else base j

/-- Replace only the generated NAND at the intermediate tick.
The uncorrected branch uses its actual value. -/
def patch (x : Row) (n : Nat) (u : Bool) : Row :=
  fun j => if j=point n-4 then u else run x 11 j

def send (x : Row) (n : Nat) (u : Bool) := run (patch x n u) 3
def delay (n : Nat) (u : Bool) := 12+28*n+7*u.toNat

private def Window (x : Row) (i : Int) (k w : Nat) :=
  ∀ j : Nat,j<k → x (i+↑j)=w.testBit j

private theorem shrink {x : Row} {i : Int} {k w t : Nat} (h : Window x i (k+2*t) w) :
    Window (run x t) (i+t) k (power t w) := by
  induction t generalizing x i w with
  | zero => simpa [run,power] using h
  | succ t ih =>
    rw [show t+1=1+t by omega,run_add,show i+↑(1+t:Nat)=i+1+↑t by omega,
      show 1+t=t+1 by omega,power]
    apply ih
    intro j b
    change Rule30.step x _=_
    rw [Rule30.step,show i+1+↑j-1=i+↑j by omega,show i+1+↑j=i+↑(j+1:Nat) by omega,
      show i+↑(j+1:Nat)+1=i+↑(j+2:Nat) by omega,h _ (by omega),h _ (by omega),
      h _ (by omega),H,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
      Nat.testBit_shiftRight,Nat.add_comm 1 j,Nat.add_comm 2 j]
    rfl

private def code (a b : Bool) := 0x593f062d93 ^^^ (2^28*a.toNat+2^29*b.toNat)
private def middle (a b : Bool) := power 11 (code a b)
private def splice (a b u : Bool) :=
  middle a b ^^^ (512*((middle a b).testBit 9 ^^ u).toNat)

variable {x : Row} {n : Nat} {a b : Bool}

private theorem prepared (h : Input x n a b) :
    Window (run x 11) (point n-13) 17 (middle a b) := by
  have f : ∀a b : Bool,∀i : Fin 39,
      (if i.val=28 then !a else if i.val=29 then !b else base (i.val-24))=
       (code a b).testBit i.val := by decide +kernel
  have z : Window x (point n-24) (17+2*11) (code a b) := by
    intro j l
    rw [h _ (by omega)]
    simp only [show point n-24+↑j=point n+4 ↔ j=28 by omega,
        show point n-24+↑j=point n+5 ↔ j=29 by omega,
        same (i:=point n-24+↑j) (j:=(j:Int)-24) (by unfold point;omega)]
    exact f a b ⟨j,l⟩
  rw [show point n-13=point n-24+↑(11:Nat) by omega]
  exact shrink z

theorem live (h : Input x n a b) : run x 11 (point n-4)= !(a && b) := by
  have f : ∀a b : Bool,(middle a b).testBit 9= !(a && b) := by decide +kernel
  rw [show point n-4=point n-13+↑(9:Nat) by omega,prepared h 9 (by decide),f]

theorem unchanged (h : Input x n a b) : send x n (!(a && b))=run x 14 := by
  have e : patch x n (!(a && b))=run x 11 := by
    funext j
    unfold patch
    split
    · rename_i g
      rw [g,live h]
    rfl
  rw [send,e,←run_add]

private theorem changed (h : Input x n a b) (u : Bool) :
    Window (send x n u) (point n-10) 11 (power 3 (splice a b u)) := by
  have f : ∀a b u : Bool,∀i : Fin 17,
      (if i.val=9 then u else (middle a b).testBit i.val)=(splice a b u).testBit i.val := by
    decide +kernel
  have g : Window (patch x n u) (point n-13) (11+2*3) (splice a b u) := by
    intro j l
    simp only [patch,show point n-13+↑j=point n-4 ↔ j=9 by omega,prepared h j l]
    exact f a b u ⟨j,l⟩
  rw [show point n-10=point n-13+↑(3:Nat) by omega]
  exact shrink g

private theorem untouched (h : Input x n a b) (t : Nat) (j : Int)
    (bnd : j+↑t<point n+4) : run x t j=tide t j := by
  have e : base=tide 0 := by funext i;simp [tide]
  have c := control 0 t
  rw [Nat.zero_add,←e] at c
  rw [←c]
  apply light_cone
  intro i _ g
  rw [h _ (by omega),if_neg (by omega),if_neg (by omega)]

theorem start (h : Input x n a b) (t : Nat) (l : t<14) : alarm x t=false := by
  rw [alarm,select (y:=tide t) (fun j e => untouched h t j (by unfold point;omega)),waiting]
  rfl

private theorem far (h : Input x n a b) (u : Bool) (j : Int)
    (l : j<point n-10) : send x n u j=base j := by
  have e : run x 14 j=base j := by
    rw [untouched h 14 j (by omega),time (s:=14) (t:=0) (by decide)]
    simp [tide]
  rw [←e,show 14=11+3 by decide,run_add,send]
  apply light_cone
  intro i _ g
  rw [patch,if_neg (by omega)]

theorem release (h : Input x n a b) (u : Bool) (on : (a || b || !u)=true) :
    Contact (send x n u) (delay n u) 0 := by
  have f : ∀a b u : Bool,(a || b || !u)=true → ∀i : Fin 11,
      (i.val<3+7*u.toNat → (power 3 (splice a b u)).testBit i.val=base (i.val-10)) ∧
      (i.val=3+7*u.toNat → (power 3 (splice a b u)).testBit i.val≠base (i.val-10)) := by
    decide +kernel
  have e (j : Int) (l : point n-10≤j) (r : j≤point n) :
      (j<point n-7+7*u.toNat → send x n u j=base j) ∧
      (j=point n-7+7*u.toNat → send x n u j≠base j) := by
    let i : Fin 11 := ⟨(j-(point n-10)).toNat,by omega⟩
    have z : (i.val : Int)=j-(point n-10) := by unfold i;dsimp;omega
    have y := changed h u i.val i.isLt
    rw [show point n-10+↑i.val=j by omega] at y
    rw [y,same (i:=j) (j:=i.val-10) (by unfold point at *;omega)]
    exact ⟨fun _ => (f a b u on i).1 (by omega),fun _ => (f a b u on i).2 (by omega)⟩
  have bnd : u.toNat≤1 := by cases u <;> decide
  refine ⟨by omega,by unfold delay;omega,?_⟩
  have z : base=tide 0 := by funext i;simp [tide]
  rw [Edge,run,←z,show front (delay n u) 0=point n-7+7*u.toNat by unfold front delay point;omega]
  constructor
  · intro j l
    by_cases g : j<point n-10
    · exact far h u j g
    exact (e j (by omega) (by omega)).1 l
  exact (e _ (by omega) (by omega)).2 rfl

end Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Gate
