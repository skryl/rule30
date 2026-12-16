import Rule30.CyclicScanHornRefeedSource

/-! Ordinary evolution in three legs. Two independent assignments to site seven are diagnostic only. Keeping each value gives exactly the untouched original trajectory at all sites and times. -/
namespace Rule30.CyclicScan.Horn.Refeed
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
set_option Elab.async false

def inlet (x : Row) := run x (quarter 2)
def oneEdit (x : Row) (u : Bool) := put (inlet x) u
def readAt (x : Row) (p q : Nat) (u : Bool) := run (oneEdit x u) (tick (second p q)-quarter 2)
def outlet (x : Row) (p q : Nat) (u : Bool) := run (oneEdit x u) (quarter (second p q)-quarter 2)
def twoEdits (x : Row) (p q : Nat) (u v : Bool) := put (outlet x p q u) v

def path (x : Row) (p q : Nat) (u v : Bool) (t : Nat) :=
  if t<quarter 2 then run x t
  else if t<quarter (second p q) then run (oneEdit x u) (t-quarter 2)
  else run (twoEdits x p q u v) (t-quarter (second p q))

theorem interval (p q : Nat) :
    2<second p q ∧ second p q<early p q ∧ second p q<late p q := by
  unfold late early second first
  omega

theorem clock (p q : Nat) :
    quarter 2<tick (second p q) ∧ tick (second p q)<quarter (second p q) ∧
    quarter (second p q)<tick (early p q) ∧ tick (early p q)<tick (late p q) := by
  have h := interval p q
  have k := dates p q
  unfold quarter tick period
  omega

variable {x : Row} {p q : Nat} {a : Bool}

theorem inputReady (g : Ready x p q a true) : Dock (inlet x) p q 2 a :=
  ordinary g (by decide) (by have := dates p q;omega)

theorem firstReady (g : Ready x p q a true) (u : Bool) : Dock (oneEdit x u) p q 2 u :=
  (inputReady g).update u

theorem generated (g : Ready x p q a true) (u : Bool) :
    Dock (outlet x p q u) p q (second p q) u :=
  (firstReady g u).later (Nat.le_refl _) (interval _ _).1 (interval _ _).2.1

theorem secondReady (g : Ready x p q a true) (u v : Bool) :
    Dock (twoEdits x p q u v) p q (second p q) v :=
  (generated g u).update v

theorem transmitted (x : Row) (p q : Nat) (u : Bool) :
    outlet x p q u=run (readAt x p q u) period := by
  have h := clock p q
  rw [outlet,readAt,←run_add]
  apply congrArg (run (oneEdit x u))
  unfold quarter at *
  omega

theorem ordinaryPath (g : Ready x p q a true) (t : Nat) : path x p q a a t=run x t := by
  have k := clock p q
  have f : oneEdit x a=inlet x := (inputReady g).same
  have s : twoEdits x p q a a=outlet x p q a := (generated g a).same
  rw [path]
  split
  · rfl
  split
  · rw [f,inlet,←run_add,Nat.add_sub_of_le (by omega)]
  rw [s,outlet,f,inlet,←run_add x,Nat.add_sub_of_le (by omega),←run_add,Nat.add_sub_of_le (by omega)]

end Rule30.CyclicScan.Horn.Refeed
