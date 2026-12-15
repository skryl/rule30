import Rule30.CompassBellCrestTempoFieldCarryCarol

/-! An arbitrary stream of independent inputs. The first one may occur at any slot or never. The input assignment for a slot inspects just one stream bit. -/
namespace Rule30.ForwardLoom.Carol
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay)
open Canal.Compare (origin base intact)
open Beacon (epoch site cut depth locate)
open Watched.Control.Seven.Edge.Sound.Port (West)

def slot (j : Nat) := 2*j+3
def enabled (s : Nat → Bool) (n : Nat) :=
  if slot ((n-3)/2)=n then s ((n-3)/2) else false
def row (s : Nat → Bool) : Row := fun i =>
  if i≤cut 0 then base i else
    let n := locate i i.toNat
    if enabled s n then patch n i else base i

def Earlier (s : Nat → Bool) (j : Nat) := ∀k,k<j → s k=false
def Leads (s : Nat → Bool) (j : Nat) := Earlier s j ∧ s j=true
def Before (x : Row) (j : Nat) := Beacon.Past x (slot j)
def Band (x : Row) (j : Nat) (b : Bool) :=
  West (if b then patch (slot j) else base) x (cut (slot j+1))

variable {s : Nat → Bool} {n j : Nat} {x : Row} {b : Bool}

theorem choice (s : Nat → Bool) (j : Nat) : enabled s (slot j)=s j := by
  rw [enabled,show (slot j-3)/2=j by unfold slot;omega,if_pos rfl]

theorem earlier (h : Earlier s j) (l : n<slot j) : enabled s n=false := by
  rw [enabled];split
  · exact h _ (by unfold slot at *;omega)
  rfl

theorem entry (s : Nat → Bool) (n : Nat) (i : Int) (l : cut n<i) (u : i≤cut (n+1)) :
    row s i=(if enabled s n then patch n else base) i := by
  have h := Beacon.room n
  unfold epoch at h
  have p := Beacon.monotone (Nat.zero_le n)
  rw [row,if_neg (by omega),Beacon.located l u (show n≤i.toNat by omega)]
  dsimp only;split <;> rfl

theorem past (h : Earlier s j) : Before (row s) j := by
  have g (n : Nat) (c : n≤slot j) : West base (row s) (cut n) := by
    induction n with
    | zero =>
      intro i l
      rw [row,if_pos l]
    | succ n ih =>
      intro i l
      by_cases a : i≤cut n
      · exact ih (by omega) _ a
      rw [entry _ n _ (by omega) l,earlier h (by omega),if_neg (by decide)]
  exact g _ (Nat.le_refl _)

theorem band (h : Earlier s j) : Band (row s) j (s j) := by
  intro i l
  by_cases a : i≤cut (slot j)
  · rw [←past h i a];split
    · exact (stock _ _ a).symm
    rfl
  rw [entry _ _ _ (by omega) l,choice]

def time (j : Nat) := epoch (slot j)
def place (j : Nat) := site (slot j)
def distance (j : Nat) := rank (slot j)
def job (j : Nat) := sender (slot j)

theorem position (j : Nat) : Canal.site (distance j)=place j := aligned _

theorem Band.before (h : Band x j b) : Before x j := by
  intro i l
  apply Eq.trans _ (h _ (Int.le_trans l (Beacon.monotone (Nat.le_succ _))))
  split
  · exact stock _ _ l
  rfl

theorem Band.load (h : Band x j b) :
    West (if b then job j else base) (run x (time j)) (place j+1800) := by
  have a := West.move h (time j)
  have e : run (if b then patch (slot j) else base) (time j)=(if b then job j else base) := by
    cases b <;> simp [time,job,Beacon.cadence,installed]
  rw [e] at a
  apply a.trim
  have q := (Beacon.distance (slot j)).2
  unfold time place epoch
  have : 3≤slot j := by unfold slot;omega
  omega

end Rule30.ForwardLoom.Carol
