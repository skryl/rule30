import Rule30.CompassBellCrestPotentialRoot

/-!
A single phase register tracks the global clock after calibration.
Each output slot needs only the invariant residue and one initial
label, plus its path through the fixed table.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential.Law
open Pulse (Word)
open Plan (Target)
open Aligned (Before frame after originPhase residue)
open Padded (span)

variable {p : Target} (a : Law p)

def clock (w : Word) : Nat → p.Phase
  | 0 => residue p w.length
  | d+1 => Aligned.shift p (a.bias w) (a.φ (clock w d)).val

def phaseAt (w : Word) : Nat → p.Phase
  | 0 => originPhase p
  | d+1 => a.clock w d

def recover (w : Word) (d : Nat) : p.Frame :=
  ⟨a.phaseAt w d, List.ofFn fun i : Fin (span p w d) =>
    strip (a.path (a.bias w) w d i.val)⟩

variable {w : Word} {d : Nat}

theorem fields (h : Before p (p.start w) d) :
    let s := frame p (p.start w) d
    a.Ready (a.bias w) s ∧ a.clock w d=after p s := by
  induction d with
  | zero =>
    refine ⟨(a.initial w).1,?_⟩
    change a.clock w 0=after p (p.start w)
    simp only [clock,Aligned.sourcePhase,Target.start,Plan.erase_pack,residue,originPhase]
  | succ d ih =>
    specialize ih (fun i l => h i (by omega))
    have g := a.step _ _ ih.1 (h d (by omega))
    dsimp only at ih ⊢
    rw [Aligned.more,clock,ih.2,a.endpoint _ _ ih.1 (h d (by omega))]
    exact ⟨g.1,rfl⟩

theorem phase (h : Before p (p.start w) d) :
    a.phaseAt w d=(frame p (p.start w) d).q := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [phaseAt,Aligned.more]
    exact (a.fields (d:=d) (fun i l => h i (by omega))).2

theorem node (h : Before p (p.start w) d) (i : Nat) :
    (a.tagged (frame p (p.start w) d))[i]?.getD none=a.path (a.bias w) w d i := by
  induction d generalizing i with
  | zero => exact a.root w i
  | succ d ih =>
    have e : Before p (p.start w) d := fun j l => h j (by omega)
    rw [Aligned.more,a.transfer _ _ (a.fields e).1 (h d (by omega)),lookup,path,ih e]

theorem cell (h : Before p (p.start w) d) (i : Nat) :
    (frame p (p.start w) d).cells[i]?.getD none=strip (a.path (a.bias w) w d i) := by
  rw [←a.node h i]
  let s := frame p (p.start w) d
  have g : s.cells[i]?=(a.tagged s)[i]?.map strip := by
    rw [←List.getElem?_map,tagged,erased]
  change s.cells[i]?.getD none=strip ((a.tagged s)[i]?.getD none)
  rw [g]
  cases (a.tagged s)[i]? <;> rfl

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

theorem independent {v : Word} (e : p.Phase) (i : Nat)
    (b : a.seed w (i/p.width^d)=a.seed v (i/p.width^d)) :
    a.path e w d i=a.path e v d i := by
  induction d generalizing i with
  | zero => rw [Nat.pow_zero,Nat.div_one] at b;exact b
  | succ d ih =>
    rw [path,path,ih (i/p.width)]
    rwa [Nat.div_div_eq_div_mul,←Nat.pow_succ']

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential.Law
