import Rule30.GridDelayIncrement
import Rule30.Pulse

/-!
The two-bit result acts on an arbitrary surviving lower tape. Two
further bits undergo a nonlinear update. One tick later a tape bit
toggles exactly when the newly calculated register is nonzero.
-/
namespace Rule30.Grid.DelayWord.Tape
open Increment (Digit enc Ready Holds)
open Ruler (frame)
open HiddenTile (Strip)

def first (a : Digit) (s d : Bool) : Bool :=
  d ^^ if s then decide (a.val=0 ∨ a.val=3) else true

def second (a : Digit) (s d e : Bool) : Bool :=
  e ^^ if s then decide (a.val=0) else !(d ^^ decide (a.val=3))

def pair (d e : Bool) := 2*d.toNat+e.toNat

def code (a : Digit) (s d e : Bool) := 4*Increment.packed a s+pair d e

theorem table : ∀ (a : Digit) (s d e : Bool),
    Receiver.evolved 8 (code a s d e)%16=
    4*enc (Increment.add a s)+pair (first a s d) (second a s d e) := by
  decide +kernel

theorem nonlinear {x : Row} {r : Int} {a : Digit} {s : Bool} (h : Ready x r a s) :
    let d := x (r-6)
    let e := x (r-7)
    let y := frame x 8
    Holds y r (Increment.add a s) ∧ y (r-6)=first a s d ∧ y (r-7)=second a s d e := by
  let d := x (r-6)
  let e := x (r-7)
  have p : Strip x (r-5-↑(2:Nat)) 2 (pair d e) := by
    intro i l
    rcases show i=0 ∨ i=1 by omega with g|g
    · rw [g,show r-5-↑(2:Nat)+↑(0:Nat)=r-7 by omega]
      exact (show ∀ d e, e=(pair d e).testBit 0 by decide) d e
    rw [g,show r-5-↑(2:Nat)+↑(1:Nat)=r-6 by omega]
    exact (show ∀ d e, d=(pair d e).testBit 1 by decide) d e
  have c := HiddenTile.Pace.join (j:=r-5) (l:=2) p h
    ((show ∀ d e,pair d e<2^2 by decide) d e)
  have z := (Receiver.cone c 8).trim (m:=4) (by decide) (table a s d e)
  have u := z 1 (by decide)
  have v := z 0 (by decide)
  have f : ∀ (b : Digit) (w y : Bool),
      (4*enc b+pair w y).testBit 1=w ∧ (4*enc b+pair w y).testBit 0=y := by decide
  rw [show r-5-↑(2:Nat)+↑(1:Nat)=r-6 by omega,(f ..).1] at u
  rw [show r-5-↑(2:Nat)+↑(0:Nat)=r-7 by omega,(f ..).2] at v
  exact ⟨(Increment.effect h).2.1,u,v⟩

theorem test {x : Row} {r : Int} {a : Digit} (h : Holds x r a) :
    frame x 1 (r-6)=(x (r-6) ^^ decide (a.val≠0)) := by
  have u := h 0 (by decide)
  have v := h 1 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at u
  rw [show r-5+↑(1:Nat)=r-4 by omega] at v
  rw [show (1:Nat)=0+1 by rfl,HiddenTile.advance,Ruler.origin,
    show r-6+1=r-5 by omega,show r-6+2=r-4 by omega,u,v,localRule]
  rw [(show ∀ a : Digit, ((enc a).testBit 0 || (enc a).testBit 1)=decide (a.val≠0)
    by decide) a]

def install (x : Word) (k : Nat) (a : Digit) (w : Row) : Row := fun i =>
  if i<Drift.ray k-5 then w i else Increment.row x k a i

theorem active (x : Word) (k : Nat) (a : Digit) (w : Row) :
    Ready (frame (install x k a w) (Drift.arrival x k+1)) (Drift.ray k)
      (Increment.sum a (Increment.residue x k) (Drift.direction x)) (Drift.direction x) := by
  intro i h
  have u : ∀ j≥Drift.ray k-5, install x k a w j=Increment.row x k a j := by
    intro j l;rw [install,if_neg (by omega)]
  rw [Ruler.same u _ _ (by omega)]
  exact Increment.live x k a i h

theorem automatic (x : Word) (k : Nat) (a : Digit) (w : Row) :
    let r := Drift.ray k
    let t := Drift.arrival x k
    let y := install x k a w
    let s := Drift.direction x
    let q := Increment.sum a (Increment.residue x k) s
    let b := Increment.add q s
    let d := frame y (t+1) (r-6)
    let e := frame y (t+1) (r-7)
    Holds (frame y (t+9)) r b ∧
    frame y (t+9) (r-6)=first q s d ∧
    frame y (t+9) (r-7)=second q s d e ∧
    frame y (t+10) (r-6)=(first q s d ^^ decide (b.val≠0)) := by
  have z := nonlinear (active x k a w)
  dsimp only at z
  rw [←Ruler.add] at z
  have g := test z.1
  rw [←Ruler.add,z.2.1] at g
  exact ⟨z.1,z.2.1,z.2.2,g⟩

/-- At every tick the whole physical interval still distinguishes
all initial words on that interval, no matter what lies farther west. -/
theorem survives (x : Word) (k : Nat) (a : Digit) (w v : Row) (t m : Nat)
    (eq : ∀ i, Drift.ray k-5-↑m≤i → i<Drift.ray k-5 →
      frame (install x k a w) t i=frame (install x k a v) t i) :
    ∀ i, Drift.ray k-5-↑m≤i → i<Drift.ray k-5 → w i=v i := by
  induction m with
  | zero => intro i l r;omega
  | succ m ih =>
    have e := ih fun i l r => eq i (by omega) r
    intro i l r
    by_cases b : Drift.ray k-5-↑m≤i
    · exact e i b r
    apply Classical.byContradiction
    intro j
    have z : Rightmost (install x k a w) (install x k a v) i := by
      constructor
      · rw [install,install,if_pos r,if_pos r];exact j
      intro s g
      unfold install
      split
      · exact e s (by omega) (by omega)
      rfl
    exact (Ruler.front z t).1 (eq i l r)

def east (x : Word) := Drift.width0 x+957
def span (k m : Nat) := 49104*k+5+m

theorem blank (x : Word) (k : Nat) (a : Digit) (w : Row) :
    Pulse.Blank (install x k a w) (east x) := by
  intro i h
  unfold east at h
  rw [install,if_neg (by unfold Drift.ray;omega),Increment.row,
    Receiver.outside _ _ _ _ _ (by right;unfold Drift.ray;omega),
    (Drift.exterior x i).2 (by omega)]

/-- Every finite interval and the entire active register return
together on the same right-moving rays. -/
theorem return_all (x : Word) (k : Nat) (a : Digit) (w : Row) (m t j : Nat)
    (i : Int) (h : Drift.ray k-5-↑m≤i) :
    frame (install x k a w) (t+j*Pulse.delay (east x) (span k m)) i=
      frame (install x k a w) t i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,←Nat.add_assoc]
    exact (Pulse.periodic (blank x k a w) _ (span k m) i
      (by unfold Drift.ray at h;unfold span;omega)).trans ih

end Rule30.Grid.DelayWord.Tape
