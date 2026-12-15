import Rule30.ForwardLoomBeaconLayout

/-! A possibly infinite row of independent commands. The time
and location of every writer are fixed, whether or not a previous
command has already decided the stationary outcome. -/
namespace Rule30.ForwardLoom.Beacon
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal.Compare (base)
open HiddenTile.Fir (view)
open Watched.Control.Seven.Edge.Sound.Port (West)

abbrev Stream := Nat → Job
def locate (i : Int) : Nat → Nat
  | 0 => 0
  | k+1 => if cut (k+1)<i then k+1 else locate i k

def row (f : Stream) : Row := fun i =>
  if i≤cut 0 then base i else
    let n := locate i i.toNat
    patch n (f n) i

def Entry (x : Row) (n : Nat) (s : Job) :=
  ∀i,cut n<i → i≤cut (n+1) → x i=patch n s i

def Past (x : Row) (n : Nat) := West base x (cut n)

def snapshot (x : Row) (n : Nat) := view (run x (epoch n)) (site n+7)
def Preset (x : Row) (n : Nat) (v : Bool) := Past x n ∧ Entry x n (some v)

variable {s : Job} {v : Bool} {n j k : Nat} {x : Row} {i : Int} {f : Stream}

theorem located (u : cut n<i) (l : i≤cut (n+1)) (e : n≤k) : locate i k=n := by
  induction k with
  | zero => rw [locate];omega
  | succ k ih =>
    rw [locate]
    by_cases h : n=k+1
    · rw [←h,if_pos u]
    have a := monotone (show n+1≤k+1 by omega)
    rw [if_neg (by omega),ih (by omega)]

theorem entry (f : Stream) (n : Nat) : Entry (row f) n (f n) := by
  intro i u l
  have h := room n
  unfold epoch at h
  have p := monotone (Nat.zero_le n)
  rw [row,if_neg (by omega),located u l (show n≤i.toNat by omega)]

theorem Entry.local (a : Entry x n s) {j : Int} (l : 0≤j) (u : j≤251) :
    run x (epoch n) (site n+j)=installed n s (site n+j) := by
  have h (t : Nat) (r : Int) (p : cut n<r-↑t) (q : r+↑t≤cut (n+1)) :
      run x t r=run (patch n s) t r := by
    induction t generalizing r with
    | zero => exact a _ (by omega) (by omega)
    | succ t ih =>
      rw [run,run,step,step,ih _ (by omega) (by omega),
        ih _ (by omega) (by omega),ih _ (by omega) (by omega)]
  obtain ⟨p,q⟩ := distance n
  rw [h _ _ (by unfold epoch;omega) (by unfold epoch;omega),returnTo]

theorem Entry.window (a : Entry x n s) : Window (snapshot x n) s := by
  intro j u l
  have r := ready n s j u l
  rw [view,show site n+7+(0+↑j)=site n+(7+↑j) by omega] at r
  rw [snapshot,view,show site n+7+(0+↑j)=site n+(7+↑j) by omega,a.local (by omega) (by omega),r]

theorem scheduled (f : Stream) (n : Nat) : Window (snapshot (row f) n) (f n) :=
  (entry _ _).window

theorem Past.next (h : Past x n) (a : Entry x n none) : Past x (n+1) := by
  intro i l
  by_cases q : i≤cut n
  · exact h i q
  exact (a i (by omega) l).symm

theorem past (a : ∀j<n,f j=none) : Past (row f) n := by
  induction n with
  | zero =>
    intro i l
    rw [row,if_pos l]
  | succ n ih =>
    apply (ih (fun j l => a _ (by omega))).next
    rw [←a n (by omega)]
    exact entry f n

theorem Preset.west (a : Preset x n v) :
    West (patch n (some v)) x (cut (n+1)) := by
  intro i l
  by_cases e : i≤cut n
  · exact ((stock n (some v)) _ e).symm.trans (a.1 _ e)
  exact (a.2 _ (by omega) l).symm

theorem Preset.reached (a : Preset x n v) :
    West (board (site n) v) (run x (epoch n)) (site n+533) := by
  have u := a.west.move (epoch n)
  rw [returnTo] at u
  exact u.trim (by have := (distance n).2;unfold epoch;omega)

end Rule30.ForwardLoom.Beacon
