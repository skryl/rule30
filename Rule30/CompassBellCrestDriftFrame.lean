import Rule30.CompassBellCrestDriftRoot

/-!
Recover a whole padded frame with one path per cell. The global
phase needs only two running residues. Neither computation runs
through earlier source commands or intermediate source frames.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform.Pattern
open Pulse (Word)
open Plan (Target)
open Aligned (Before frame after roots originPhase residue)
open Padded (span)

variable {p : Target} (a : Pattern p)

def clock (w : Word) : Nat → p.Phase × p.Phase
  | 0 => (residue p w.length,residue p (w.count true))
  | d+1 =>
    let z := clock w d
    (roll p z.1 a.stride z.2, scale p a.weight z.2)

def phaseAt (w : Word) : Nat → p.Phase
  | 0 => originPhase p
  | d+1 => (a.clock w d).1

def recover (w : Word) (d : Nat) : p.Frame :=
  ⟨a.phaseAt w d, List.ofFn fun i : Fin (span p w d) =>
    strip p (a.path w d i.val)⟩

variable {w : Word} {d : Nat}

theorem fields (h : Before p (p.start w) d) :
    let s := frame p (p.start w) d
    a.clock w d=(after p s,residue p (roots p s).length) := by
  induction d with
  | zero =>
    change a.clock w 0=(after p (p.start w),residue p (roots p (p.start w)).length)
    simp only [clock,Aligned.sourcePhase,roots,Target.start,Plan.erase_pack,population,
      residue,originPhase]
  | succ d ih =>
    have g := a.globals _ (h d (by omega))
    specialize ih (fun i l => h i (by omega))
    dsimp only at g ih ⊢
    rw [Aligned.more,clock,ih,g.1,g.2]

theorem phase (h : Before p (p.start w) d) :
    a.phaseAt w d=(frame p (p.start w) d).q := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [phaseAt,Aligned.more]
    exact congrArg Prod.fst (a.fields (d:=d) (fun i l => h i (by omega)))

theorem node (h : Before p (p.start w) d) (i : Nat) :
    (tagged p (frame p (p.start w) d))[i]?.getD none=a.path w d i := by
  induction d generalizing i with
  | zero => exact start p w i
  | succ d ih =>
    have e : Before p (p.start w) d := fun j l => h j (by omega)
    rw [Aligned.more,a.transfer _ (h d (by omega)),lookup,path,ih e]

theorem cell (h : Before p (p.start w) d) (i : Nat) :
    (frame p (p.start w) d).cells[i]?.getD none=strip p (a.path w d i) := by
  rw [←a.node h i]
  let s := frame p (p.start w) d
  have g : s.cells[i]?=(tagged p s)[i]?.map (strip p) := by
    rw [←List.getElem?_map,tagged,erased]
  change s.cells[i]?.getD none=strip p ((tagged p s)[i]?.getD none)
  rw [g]
  cases (tagged p s)[i]? <;> rfl

theorem correct : Deck.Correct a.recover := by
  intro w d h
  have u : (a.recover w d).cells=(frame p (p.start w) d).cells := by
    apply List.ext_getElem (by simp only [recover,List.length_ofFn,Padded.width])
    intro i _ l
    have g := a.cell h i
    rw [List.getElem?_eq_getElem l] at g
    simp only [recover,List.getElem_ofFn]
    exact g.symm
  change Target.Frame.mk (a.phaseAt w d) (a.recover w d).cells=_
  rw [a.phase h,u]

theorem independent {v : Word} (i : Nat)
    (e : Uniform.initial p w (i/p.width^d)=Uniform.initial p v (i/p.width^d)) :
    a.path w d i=a.path v d i := by
  induction d generalizing i with
  | zero => rw [Nat.pow_zero,Nat.div_one] at e;exact e
  | succ d ih =>
    rw [path,path,ih (i/p.width)]
    rwa [Nat.div_div_eq_div_mul,←Nat.pow_succ']

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform.Pattern
