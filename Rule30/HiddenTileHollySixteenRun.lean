import Rule30.HiddenTileHollySixteenRead
import Rule30.HiddenTileBirchFeed

/-! The four-bit observable advances indefinitely on a single
moving orbit. A finite supply instead ends in the wide launcher. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen
open Fir (view)
open Routing.Op (LeftEq)

def build : Nat → Row → Row
  | 0,y => y
  | k+1,y => feed (build k y)

def phase (i : Nibble) : Nat → Nibble
  | 0 => i
  | k+1 => next (phase i k)

def orbit (x : Row) (k : Nat) := view (run x (16*k)) (-7*↑k)

def circulating : Row := fun j =>
  if j<0 then build ((-j).toNat/23+1) (fun _ => false) j else false

def place (y : Row) (i : Nibble) : Row := fun j =>
  if j<0 then y j else (code i).testBit j.toNat

theorem placed (y : Row) (i : Nibble) : Ready (place y i) y i := by
  constructor
  · intro j l;exact if_pos l
  intro j _
  simp [place,show ¬(↑j:Int)<0 by omega]

variable {x y : Row} {i : Nibble} {k : Nat}

theorem same (j : Int) (_l : j<0)
    (g : ∀t,j+23≤t → t<0 → x t=y t) : feed x j=feed y j := by
  rw [feed,feed]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro u a b
    rw [view,view]
    exact g _ (by omega) (by omega)
  rfl

theorem stable (n m : Nat) (j : Int) (l : j<0)
    (a : -j≤23*↑n) (b : -j≤23*↑m) :
    build n x j=build m y j := by
  induction n generalizing m j with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [build,build]
      apply same _ l
      intro t p q
      exact ih _ _ q (by omega) (by omega)

theorem installed : LeftEq circulating (feed circulating) := by
  intro j l
  rw [circulating,if_pos l,build]
  apply same _ l
  intro u a b
  rw [circulating,if_pos b]
  exact stable _ _ _ b (by omega) (by omega)

theorem origin (x : Row) : orbit x 0=x := by
  funext j;simp [orbit,view,run]

theorem advance (x : Row) (k : Nat) : orbit x (k+1)=slide (orbit x k) := by
  funext j
  rw [slide,orbit,orbit,Fir.view_run,←run_add,Nat.mul_succ,view,view,view]
  congr 1;omega

theorem phase.add (i : Nibble) (k m : Nat) : phase i (k+m)=phase (phase i k) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,phase,ih,phase]

theorem phase.cycle (i : Nibble) (k : Nat) : phase i (k+16)=phase i k := by
  have h : ∀j : Nibble,phase j 16=j := by decide +kernel
  rw [phase.add,h]

theorem Ready.after (g : Ready x (build k y) i) :
    Ready (orbit x k) y (phase i k) := by
  induction k generalizing y with
  | zero => rw [origin];exact g
  | succ k ih =>
    have e : build (k+1) y=build k (feed y) := by
      clear g ih
      induction k with
      | zero => rfl
      | succ k a => rw [build,a];rfl
    rw [e] at g
    rw [advance,phase]
    exact (ih g).spin

theorem Ready.always (g : Ready x circulating i) (n : Nat) :
    Ready (orbit x n) (feed circulating) (phase i n) := by
  induction n with
  | zero => rw [origin];exact ⟨g.base.trans installed,g.word⟩
  | succ n ih =>
    rw [advance,phase]
    exact ⟨ih.spin.base.trans installed,ih.spin.word⟩

theorem Ready.read (g : Ready x circulating i) (n : Nat) (j : Fin 4) :
    run x (16*n+10) (-7*↑n+↑(tap j))=(live (phase i n)).val.testBit j.val := by
  have h := (g.always n).taps j
  rw [orbit,Fir.view_run,←run_add,view] at h
  exact h

theorem Ready.fire (g : Ready x (build k (Launch y)) i) :
    LeftEq (view (run x (16*k+653)) (-7*↑k-646)) y ∧
    ∀j : Fin 4,run x (16*k+653) (-7*↑k-646+↑(bitSite j))=
      (sentBits (phase i k)).val.testBit j.val := by
  constructor
  · intro j l
    have h := (launch g.after).1 _ l
    rw [start,orbit,Fir.view_run,←run_add,view,view] at h
    rw [view,←h]
    exact congrArg (run x (16*k+653)) (by omega)
  intro j
  have h := g.after.output j
  rw [orbit,Fir.view_run,←run_add,view] at h
  rw [←h]
  exact congrArg (run x (16*k+653)) (by omega)

end Rule30.HiddenTile.Holly.Home.Sixteen
