import Rule30.CompassGrowthCounterRaceBridge

/-!
At a common inlet P, every initial site below P depends only
on X, and every site at or above P only on Y. The ordinary
spacetime above P−T+t is exactly the uninterrupted Y wave.
On X≤Y the west at T is the same idle receiver for all X,Y.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
open Quick.Seven.Library.Steer.Back (repair restore)

def budget (m : Nat) := 40*m
def depth (m : Nat) := 39*m
def flight (m : Nat) := Relay.travel (budget m) (depth m)
def port (m : Nat) := Relay.port (budget m) (depth m)
def idle (m : Nat) := Relay.idle (budget m) (depth m)
def ray (m x : Nat) := port m-↑(launch x)
def board (m x : Nat) : Row := fun j =>
  if j<port m then idle m j else run (ref (port m)) (launch x) j
def lower (m x : Nat) := repair (ref (port m)) (launch x) (port m-1) (board m x)
def physical (m x y : Nat) : Row := fun j =>
  if j<port m then lower m x j else sky (port m) y j

theorem duration (m : Nat) : flight m=22*m+6 := by
  unfold flight Relay.travel Relay.horizon Relay.tick budget depth
  omega

theorem separate (m x y x' y' : Nat) (j : Int) :
    (j<port m → physical m x y j=physical m x y' j) ∧
    (port m≤j → physical m x y j=physical m x' y j) :=
  ⟨fun h => by simp [physical,h],fun h => by simp [physical,Int.not_lt.mpr h]⟩

theorem restored (m x : Nat) :
    run (lower m x) (launch x)=board m x ∧
    ∀t≤launch x,∀j≥ray m x+↑t,run (lower m x) t j=run (ref (port m)) t j := by
  have e : ∀j>port m-1,board m x j=run (ref (port m)) (launch x) j := by
    intro j h
    rw [board,if_neg (by omega)]
  exact ⟨(restore e).1,fun t h j l => (restore e).2 t h j (by unfold ray at l;omega)⟩

variable {m x y i t : Nat} {j : Int}

theorem above (l : ray m x+↑t≤j) :
    run (physical m x y) t j=run (sky (port m) y) t j := by
  apply light_cone
  intro k v _
  rw [physical]
  split
  · rename_i h
    have g := (restored m x).2 0 (by omega) k (by omega)
    have u := west (Nat.zero_le y) (Nat.le_refl (turn 0)) h
    exact g.trans u.symm
  rfl

theorem below (h : x≤y) (l : t≤turn x) (u : j<port m) :
    run (physical m x y) t j=run (lower m x) t j := by
  induction t generalizing j with
  | zero => exact if_pos u
  | succ t ih =>
    by_cases q : ray m x+↑(t+1:Nat)≤j
    · rw [above q,(restored m x).2 _ (by unfold launch;omega) _ q,west h l u]
    have a : j+1<port m := by unfold ray launch at q;omega
    rw [run,run,step,step,ih (by omega) (by omega),ih (by omega) u,ih (by omega) a]

theorem low (h : x≤y) (u : j≤port m) :
    run (physical m x y) (turn x) j=run (lower m x) (turn x) j := by
  by_cases b : j=port m
  · subst j
    have q : ray m x+↑(turn x)≤port m := by unfold ray launch;omega
    rw [above q,(restored m x).2 _ (by unfold launch;omega) _ q,atTurn h]
  exact below h (by omega) (by omega)

theorem fresh (h : x≤y) :
    Relay.Fresh (budget m) (depth m) (run (physical m x y) (launch x)) := by
  intro j l
  change j<port m at l
  rw [launch,run,step,low h (by omega),low h (by omega),low h (by omega)]
  change run (lower m x) (launch x) j=_
  rw [(restored m x).1,board,if_pos l]
  rfl

theorem sample (h : x+i≤y) :
    run (physical m x y) (visit x i+1) (site (port m) i)=decide (x+i=y) := by
  rw [above (by unfold ray launch site visit;omega),reads h]

theorem pay (h : x+i<y) :
    run (physical m x y) (visit x i+1+1) (site (port m) i+1)=true := by
  rw [above (by unfold ray launch site visit;omega),writes h]

theorem contact (h : x≤y) :
    run (physical m x y) (launch x) (port m)=decide (x=y) := by
  simpa [visit,site,launch] using sample (m:=m) (x:=x) (i:=0) (y:=y) (by omega)

theorem pair (l : i≤x) (h : i≤y) :
    run (physical m x y) (turn i+1) (port m)=decide (i=y) := by
  rw [above (by unfold ray launch turn;omega)]
  simpa [visit,site] using reads (p:=port m) (x:=i) (i:=0) (y:=y) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
