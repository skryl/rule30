import Rule30.BobbinLanesPin

/-!
A program prefix of length k fixes the entire western interval
through site −61,786−69,537k. This holds for every continuation.
-/
namespace Rule30.ForwardLoom.Bobbin.Lanes
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000
open HiddenTile.Fir (view)

def extent (k : Nat) := 61786+69537*k
def Common (p q : Program) (n m k : Nat) := ∀ r<k,p (n+r)=q (m+r)
def Near (x y : Row) (w : Nat) := ∀ j : Int, -↑w≤j → j<0 → x j=y j

variable {x y : Row} {p q : Program} {n m k : Nat} {j : Int} {i s : Value}

private theorem sameOutlet (a b : Op) (l : j<0) (h : -1597≤j) :
    outlet a x j=outlet b y j := by
  have p : guard 431285=true := by have z := advanceSafe;simpa [advance] using z
  rw [outlet,outlet,Station.supply,Station.supply]
  apply batchSame _ inSafe.1 l
  intro u v w
  change j+19*↑(35:Nat)≤u at v
  apply batchSame _ inSafe.2 w
  intro e f g
  change u+19*↑(32:Nat)≤e at f
  rw [stage,stage,carry,carry]
  apply batchSame _ (by simp [p]) g
  rw [List.length_replicate]
  intro d r l'
  rw [show d=(-1:Int) by omega,westOne,westOne]

theorem fixed (a b : Op) (x y : Row) :
    Near (circuit a x) (circuit b y) 61786 := by
  intro j h l
  rw [circuit,circuit,Launch,Launch]
  apply batchSame send outgoing l
  intro r z _
  change j+19*↑(25:Nat)≤r at z
  rw [cold,cold]
  split
  · apply HiddenTile.Birch.sameUnder _ _ _ _ (by omega)
    intro t u _
    rw [view,view]
    apply armSame 5752
    intro s v w
    apply batchSame land incoming w
    intro c d e
    change s+19*↑(7:Nat)≤c at d
    rw [Station.stage,Station.stage]
    apply loadSame beforeGate e
    rw [beforeCost]
    intro f g l'
    exact sameOutlet _ _ l' (by omega)
  rfl

theorem locked (h : Common p q n m k) :
    Near (deck p n) (deck q m) (extent k) := by
  induction k generalizing n m with
  | zero =>
    intro j u l
    rw [installed p n j l,installed q m j l]
    exact fixed _ _ _ _ _ u l
  | succ k ih =>
    intro j u l
    have a : Common p q (n+1) (m+1) k := by
      intro r v
      rw [show n+1+r=n+(r+1) by omega,show m+1+r=m+(r+1) by omega]
      exact h _ (by omega)
    have b : p n=q m := h 0 (by omega)
    rw [installed p n j l,installed q m j l,b]
    apply Station.same _ l
    exact fun z d f => ih a z (by unfold extent at *;omega) f

theorem start (a : Station.Ready x p n i) (b : Station.Ready y q m s)
    (h : Common p q n m k) : Near x y (extent k) := by
  intro j u l
  rw [a.base _ l,b.base _ l]
  exact locked h j u l

end Rule30.ForwardLoom.Bobbin.Lanes
