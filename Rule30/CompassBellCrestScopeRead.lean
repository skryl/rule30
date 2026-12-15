import Rule30.CompassBellCrestScopeSense
import Rule30.CompassBellCrestScopeArchive
import Rule30.CompassBellCrestScopeBack

/-!
A finite passive observer for all live Ribbon checkpoints. Each
iteration recovers 286 predecessor rows by sweeps. The final
signature and cap determine when and where to read the original
word. There is no search through possible input words or times.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
open Pulse (Word)

def older (p : Word × Nat) : Word × Nat := (p.1,p.2+1)

def seek (x : Row) (R : Nat) : Nat → Option (Word × Nat)
  | 0 => none
  | fuel+1 =>
    match sense x R with
    | none => none
    | some true => (retrieve x R).map (fun w => (w,0))
    | some false =>
      match back x R 286 with
      | none => none
      | some y => (seek y (R-1430) fuel).map older

def recover (v : Word) :=
  let R := v.length/2
  let a := v.toArray
  seek (fun j => a[(j+↑R).toNat]?.getD false) R (R/1430+1)

def radius (w : Word) (k : Nat) := stop w.length+1430*k

variable {x : Row} {w : Word} {k R fuel : Nat}

theorem another (w : Word) (k : Nat) :
    scene w (k+1)=run (scene w k) 286 := by
  rw [scene,scene,Nat.mul_succ,run_add]

theorem seekSound (h : Live w k) (m : Match x (scene w k) R) (n : Nat) :
    seek x R n=some (w,k) ∨ seek x R n=none := by
  induction k generalizing x R n with
  | zero =>
    cases n with
    | zero => exact .inr rfl
    | succ n =>
      rw [seek]
      rcases sensed h m with a|a
      · rw [a]
        change (retrieve x R).map (fun v => (v,0))=_ ∨ (retrieve x R).map (fun v => (v,0))=_
        rw [retrieved (w:=w) m]
        split
        · exact .inl rfl
        exact .inr rfl
      rw [a];exact .inr rfl
  | succ k ih =>
    cases n with
    | zero => exact .inr rfl
    | succ n =>
      rw [seek]
      rcases sensed h m with a|a
      · rw [a]
        cases e : back x R 286 with
        | none => simp [e]
        | some y =>
          rw [another] at m
          have g : Match y (scene w k) ↑(R-1430:Nat) := backSound (n:=286) (y:=scene w k) m e
          rcases ih (h.prior (by omega)) g n with b|b <;> simp [e,b,older]
      rw [a];exact .inr rfl

theorem seekComplete (h : Live w k) (m : Match x (scene w k) R)
    (e : radius w k≤R) (l : k<fuel) : seek x R fuel=some (w,k) := by
  unfold radius at e
  induction k generalizing x R fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ n =>
      rw [seek,sensedFull h m (by omega)]
      change (retrieve x R).map (fun v => (v,0))=_
      rw [retrieved (w:=w) m,if_pos (by omega)]
      rfl
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      rw [seek,sensedFull h m (by omega)]
      rw [another] at m
      obtain ⟨y,b⟩ := backComplete (n:=286) (y:=scene w k) m ((suffix w).after (286*k)) (by omega) (by omega)
      have g : Match y (scene w k) ↑(R-1430:Nat) := backSound (n:=286) (y:=scene w k) m b
      have a := ih (h.prior (by omega)) g (fuel:=n) (by omega) (by omega)
      simp [b,a,older]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
