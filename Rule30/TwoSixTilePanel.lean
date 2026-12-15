import Rule30.TwoSixTileRow

/-!
One finite row with blank tails contains the three possible layouts
side by side. Each contains a copy of the same operand. In seven
ticks all five candidate results are present. The installation
depends on the operand alone, with no selection of a control path.
-/
namespace Rule30.Two.Six.Tile

def left (n : Nat) : Int := -15*(n+2:Int)
def span (n : Nat) : Int := 30-left n

def Near (x : Row) (o : Int) (n p : Nat) (w : Word) :=
  ∀ j, left n≤j → j<30 → x (o+j)=row p w j

def panel (xs : List Nat) : Row := fun j =>
  let s := span xs.length
  if j<left xs.length ∨ 30+2*s≤j then false
  else if j<30 then row forward (data xs) j
  else if j<30+s then row backward (data xs) (j-s)
  else row keep (data xs) (j-2*s)

def lane (n : Nat) : Mode → Int
  | .twice | .third => 0
  | .triple | .half => span n
  | .stay => 2*span n

variable {x : Row} {n p : Nat} {o : Int} {w : Word}

theorem blank (xs : List Nat) (j : Int)
    (d : j<left xs.length ∨ 30+2*span xs.length≤j) : panel xs j=false := by
  simp [panel,d]

theorem ready (xs : List Nat) (m : Mode) :
    Near (panel xs) (lane xs.length m) xs.length (code m) (data xs) := by
  have a : 0<span xs.length := by unfold span left;omega
  have b : left xs.length+span xs.length=30 := by unfold span;omega
  intro j l r
  cases m <;> simp only [panel,code,lane,Int.zero_add] <;>
    split <;> first | omega | skip
  all_goals repeat' first | split | omega | rfl | (congr 1;omega)

theorem Near.fits (h : Near x o n p w) (i : Int) (a : -1≤i) (b : i≤n+2) :
    Fits x (o-15*i) p (extend w i) := by
  intro j l r
  rw [show o-15*i+j=o+(-15*i+j) by omega,h _ (by unfold left;omega) (by omega)]
  exact fit p w i j l r

theorem Near.main (h : Near x o n p w) (i : Nat) (b : i≤n+2) :
    Fits x (o+site i) p (w i) := by
  have u := h.fits i (by omega) (by omega)
  rw [extend,if_neg (by omega),show (i:Int).toNat=i by omega,show o-15*(i:Int)=o+site i by unfold site;omega] at u
  exact u

theorem Near.out {m : Mode} (h : Near x o n (code m) w)
    (v : ∀ j, w j<6) (i : Nat) (l : i≤n) :
    read (run x 7) (o+site i) m=update m w i := by
  have b := h.fits ((i:Int)-1) (by omega) (by omega)
  have eq : extend w (i-1:Int)=prev w i := by
    cases i with
    | zero => rfl
    | succ i => simp [extend,prev];omega
  rw [eq,show o-15*(i-1:Int)=o+site i+15 by unfold site;omega] at b
  have v0 : prev w i<6 := by cases i with
    | zero => exact (by decide : 0<6)
    | succ k => exact v k
  have c := h.main (i+1) (by omega)
  have d := h.main (i+2) (by omega)
  rw [show o+site (i+1)=o+site i-15 by unfold site;omega] at c
  rw [show o+site (i+2)=o+site i-15-15 by unfold site;omega] at d
  exact action b (h.main i (by omega)) c d v0 (v i) (v _)

theorem all_modes (xs : List Nat) (v : Allowed xs) (m : Mode) (i : Nat) (l : i≤xs.length) :
    read (run (panel xs) 7) (lane xs.length m+site i) m=data (sweep m 0 xs) i := by
  rw [output]
  exact (ready xs m).out v i l

theorem probes (xs : List Nat) (v : Allowed xs) :
    run (panel xs) 1 10=decide (data xs 0%2=0) ∧
    run (panel xs) 6 5=decide (data xs 0%3=0) := by
  have a := ready xs .twice
  have u := a.main 0 (by omega)
  have g := a.main 1 (by omega)
  exact test u g (v 0)

end Rule30.Two.Six.Tile
