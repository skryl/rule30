import Rule30.CompassBellApertureSevenSoundBank

/-! A finite choice of one strobe period realizes arbitrary
prescribed values across the offsets of a bank. The same phase,
moving tap and period work for every such offset. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Bank
open Rotor.Front.Pair.Compass.Queue
open ForwardLoom.Lens (stretch)
variable (u : Bank) (target : Nat → Bool)

def adjust (i m : Nat) :=
  if u.probe m (u.gap i)=target i then m else m+u.delta i

def sweep : Nat → Nat
  | 0 => 0
  | n+1 => u.adjust target (u.last-n) (sweep n)

def dial := u.sweep target (u.last+1)

theorem atStep (n : Nat) (l : n≤u.last+1) (k : Nat) (a : k≤u.last) (b : u.last<k+n) :
    u.probe (u.sweep target n) (u.gap k)=target k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sweep,adjust]
    by_cases e : u.last-n=k
    · rw [e]
      split
      · assumption
      rename_i z
      rw [u.inverse _ _ a]
      exact (Bool.eq_not_of_ne (Ne.symm z)).symm
    have g := ih (by omega) (by omega)
    split
    · exact g
    rw [u.stable _ _ _ (by omega) a,g]

theorem calibrated (i : Nat) (l : i≤u.last) :
    u.probe (u.dial target) (u.gap i)=target i :=
  u.atStep target _ (Nat.le_refl _) i l (by omega)

def master (c : Fast.Clock) (m e : Nat) := stretch (stretch c 433 0) m e

theorem tap (c : Fast.Clock) (m e k : Nat) :
    (master c m e).tap k=c.tap k := by
  rw [master,ForwardLoom.Lens.tap,ForwardLoom.Lens.tap]

theorem loaded {p : CTS.Program} {c : Fast.Clock} (h : c.Loaded p) (m e : Nat) :
    (master c m e).Loaded p := by
  exact (ForwardLoom.Lens.table (stretch c 433 0) m e _).trans
    ((ForwardLoom.Lens.table c 433 0 _).trans h)

theorem row (c : Fast.Clock) (m e n : Nat) :
    (master c m e).row n=c.row (gain m*n) := by
  rw [master,ForwardLoom.Lens.row,ForwardLoom.Lens.row,gain,Nat.mul_assoc]
  rfl

theorem rate (c : Fast.Clock) (m e : Nat) :
    (master c m e).P=c.P*gain m := by
  change c.P*Frame.factorP*ForwardLoom.Lens.factor m=_
  rw [gain,Nat.mul_assoc]

theorem realize (i : Nat) (l : i≤u.last) :
    let c := master (Flare.Focus.age u.ref u.phase) (u.dial target) 0
    c.row u.pivot (c.tap u.j)=true ∧ c.row (u.pivot+u.gap i) (c.tap u.j)=target i := by
  dsimp only
  rw [tap,row,row,Flare.Focus.aged,Flare.Focus.aged,Flare.Focus.location]
  have z := u.base (u.dial target)
  rw [probe,Nat.add_zero] at z
  exact ⟨z,u.calibrated target i l⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Bank
