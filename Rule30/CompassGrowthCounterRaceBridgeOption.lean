import Rule30.CompassGrowthCounterRaceBridgeGrowth

/-!
A second legal input for the one-site intervention. Keep the
same Y field and encode a tie in the west. Its initial low
half is independent of Y. At the X handoff the entire row,
except for the inlet, is identical to the growing input.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
open Quick.Seven.Library.Steer.Back (repair restore)
open ForwardLoom
open Scale (detector)

def switch (m x : Nat) := Growth.replace (ref (port m)) (ray m x)
  (!(ref (port m) (ray m x)))
def target (m x : Nat) := Growth.replace (board m x) (port m) true
def alternate (m x : Nat) := repair (switch m x) (launch x) (port m-1) (target m x)
def companion (m x y : Nat) : Row := fun j =>
  if j<port m then alternate m x j else sky (port m) y j

variable {m x y t : Nat} {j : Int}

theorem changed (m x : Nat) : Rightmost (switch m x) (ref (port m)) (ray m x) := by
  constructor
  · simp [switch,Growth.replace]
  intro i hi
  simp [switch,Growth.replace,show i≠ray m x by omega]

theorem rebuilt (m x : Nat) :
    run (alternate m x) (launch x)=target m x ∧
    ∀t≤launch x,∀j≥ray m x+↑t,run (alternate m x) t j=run (switch m x) t j := by
  have g := (changed m x).after (launch x)
  rw [show ray m x+↑(launch x)=port m by unfold ray;omega] at g
  have l : run (ref (port m)) (launch x) (port m)=false := by
    rw [normal,Queue.Flare.same (j:=142) (by unfold launch turn;omega)]
    decide
  have e : ∀j>port m-1,target m x j=run (switch m x) (launch x) j := by
    intro j h
    by_cases b : j=port m
    · subst j
      have f := g.1
      rw [l] at f
      simpa [target,Growth.replace] using f
    rw [target,Growth.replace,if_neg b,board,if_neg (by omega),g.2 j (by omega)]
  exact ⟨(restore e).1,fun t h j v => (restore e).2 t h j (by unfold ray at v;omega)⟩

theorem discrepancy (m x y : Nat) :
    Rightmost (companion m x y) (physical m x y) (ray m x) := by
  have l : ray m x<port m := by unfold ray launch;omega
  have hi (i : Int) (a : ray m x≤i) (b : i<port m) :
      companion m x y i=switch m x i ∧ physical m x y i=ref (port m) i := by
    rw [companion,physical,if_pos b,if_pos b]
    exact ⟨(rebuilt m x).2 0 (by omega) _ (by omega),(restored m x).2 0 (by omega) _ (by omega)⟩
  constructor
  · obtain ⟨a,b⟩ := hi _ (Int.le_refl _) l
    rw [a,b]
    exact (changed m x).1
  intro i a
  by_cases b : i<port m
  · obtain ⟨c,d⟩ := hi _ (by omega) b
    rw [c,d]
    exact (changed m x).2 _ a
  simp [companion,physical,b]

theorem preserved (h : x<y) (l : t≤launch x) (u : j<port m) :
    run (companion m x y) t j=run (alternate m x) t j := by
  have atPort (v : Nat) (a : v<launch x) :
      run (companion m x y) v (port m)=run (alternate m x) v (port m) := by
    have b : ray m x+↑v<port m := by unfold ray;omega
    rw [((discrepancy m x y).after v).2 _ b,above (by omega),
      (rebuilt m x).2 _ (by omega) _ (by omega),((changed m x).after v).2 _ b]
    exact undisturbed (by unfold head;unfold launch turn at a;omega)
  induction t generalizing j with
  | zero => exact if_pos u
  | succ t ih =>
    rw [run,run,step,step,ih (by omega) (by omega),ih (by omega) u]
    by_cases b : j+1=port m
    · rw [b,atPort _ (by omega)]
    rw [ih (by omega) (by omega)]

theorem prepared (h : x<y) :
    Relay.Fresh (budget m) (depth m) (run (companion m x y) (launch x)) := by
  intro j l
  change j<port m at l
  rw [preserved h (by omega) l,(rebuilt m x).1,target,Growth.replace,if_neg (by omega),
    board,if_pos l]
  rfl

theorem loaded (h : x<y) : run (companion m x y) (launch x) (port m)=true := by
  have g := ((discrepancy m x y).after (launch x)).1
  rw [show ray m x+↑(launch x)=port m by unfold ray;omega,contact (by omega),
    decide_eq_false (by omega)] at g
  simpa using g

theorem same (h : x<y) (l : j≠port m) :
    run (companion m x y) (launch x) j=run (physical m x y) (launch x) j := by
  by_cases a : j<port m
  · rw [prepared h j a,fresh (Nat.le_of_lt h) j a]
  exact ((discrepancy m x y).after (launch x)).2 _ (by unfold ray;omega)

theorem interchange (h : x<y) :
    let c := run (companion m x y) (launch x)
    let v := run (physical m x y) (launch x)
    Growth.replace c (port m) false=v ∧ Growth.replace v (port m) true=c := by
  have e : run (physical m x y) (launch x) (port m)=false := by
    rw [contact (by omega),decide_eq_false (by omega)]
  constructor <;> funext j <;> dsimp only <;> rw [Growth.replace]
  · split
    · subst j;exact e.symm
    exact same h (by assumption)
  split
  · subst j;exact (loaded h).symm
  exact (same h (by assumption)).symm

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
