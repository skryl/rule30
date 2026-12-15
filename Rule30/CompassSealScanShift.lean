import Rule30.CompassSealScanParse

/-!
Skip the initial run of six-bit zero groups, advancing the
cyclic phase and parity, without keeping the number skipped.
Malformed alignment is rejected before tape decoding.
-/
namespace Rule30.Rotor.Front.Pair.Compass.SealScan

open Pulse (Word)
open Plan (Target)
open Bell (unit)
variable (p : Target)

def read (q : p.Phase) (o : Bool) (r : Fin 13) (e : Nat) : Option (Word × Nat) :=
  if e%2=1 then parse p q o r (e-1)
  else if e=0 ∨ e%64≠0 then none
  else read (p.inc q) (!o) r (e/64)
termination_by e
decreasing_by omega

theorem aligned (q : p.Phase) (o : Bool) (r : Fin 13) (e : Nat)
    {a : Word × Nat} (h : read p q o r e=some a) :
    ∃ j d, d%2=1 ∧ e=unit j*d := by
  induction e using Nat.strongRecOn generalizing q o with
  | ind e ih =>
    rw [read] at h
    split at h
    · rename_i pos
      exact ⟨0,e,pos,by simp [unit]⟩
    split at h
    · contradiction
    obtain ⟨j,d,g,f⟩ := ih _ (by omega) _ _ h
    exact ⟨j+1,d,g,by rw [shift,←f];omega⟩

theorem strip (j d : Nat) (g : d%2=1) (a : Nat) (r : Fin 13) :
    read p (Bell.phase p a) (Bell.odd a) r (unit j*d)=
      parse p (Bell.phase p (a+j)) (Bell.odd (a+j)) r (d-1) := by
  induction j generalizing a with
  | zero =>
    rw [read,show unit 0*d=d by simp [unit],if_pos g,Nat.add_zero]
  | succ j ih =>
    have h := Nat.mul_pos (Bell.positive j) (show 0<d by omega)
    rw [read,shift,if_neg (by omega),if_neg (by omega),
      Nat.mul_div_cancel_left _ (by decide),Sentinel.increment,←Bell.reverse,ih,
      show a+1+j=a+(j+1) by omega]

def residue (e : Nat) : Fin 13 := ⟨e%13,Nat.mod_lt _ (by decide)⟩

def tape (e : Nat) := read p (Bell.phase p 0) false (residue e) e

theorem launch (z e : Nat) (v : Word) :
    tape p e=some (v,Bell.terminal z) ↔ ∃ j, e=Bell.launch p z j v := by
  change read p (Bell.phase p 0) (Bell.odd 0) _ _=_ ↔ _
  constructor
  · intro h
    obtain ⟨j,d,g,f⟩ := aligned _ _ _ _ _ h
    subst e
    rw [strip _ _ _ g,Nat.zero_add,parsed] at h
    exact ⟨j,by rw [Bell.launch,←h.2,show d-1+1=d by omega]⟩
  rintro ⟨j,rfl⟩
  have h : residue (Bell.launch p z j v)=code p j v := Fin.ext (Bell.residue ..)
  have g := (Bell.shape p z j v).2
  rw [h,Bell.launch,strip _ _ _ (by omega),Nat.zero_add,Nat.add_sub_cancel,parsed]
  exact ⟨rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.SealScan
