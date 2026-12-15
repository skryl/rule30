import Rule30.CompassBellCrestUniformBase

/-!
An unmarked pass writes whole appendants. Their aggregate length
and population modulo p are products of fixed residues and the
old population. Immediately before the j-th appendant the same
formulas apply with j in place of the full population.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform
open Plan (Target erase)
open Aligned (colours roots after originPhase residue)

variable (p : Target)

theorem zero (r : p.Phase) (b : Nat) : roll p r b (originPhase p)=r := by
  change Aligned.shift p r (b*0)=_
  rw [Nat.mul_zero,Aligned.still p r 0 (Nat.zero_mod _)]

theorem transfer (r : p.Phase) (b n m : Nat)
    (h : m%p.prog.size=b*n%p.prog.size) :
    Aligned.shift p r m=roll p r b (residue p n) := by
  apply Fin.ext
  simp only [roll,residue,originPhase,Aligned.shift,Nat.zero_add]
  rw [Nat.add_mod,h,←Nat.add_mod,Nat.add_mod _ (b*(n%p.prog.size)),Nat.mul_mod_mod,
    ←Nat.add_mod]

theorem step (r j : p.Phase) (b m : Nat) (h : m%p.prog.size=b%p.prog.size) :
    Aligned.shift p (roll p r b j) m=roll p r b (p.inc j) := by
  apply Fin.ext
  simp only [roll,Aligned.shift,Target.inc]
  rw [Nat.mod_add_mod, Nat.add_mod _ m,h,←Nat.add_mod,
    Nat.add_mod _ (b*((j.val+1)%p.prog.size)),Nat.mul_mod_mod,←Nat.add_mod,
    Nat.mul_succ,Nat.add_assoc]

variable {p} (a : Pattern p)

theorem Pattern.aggregate (u : List p.Phase) (h : p.mark∉u) :
    (u.flatMap p.prog.rules).length%p.prog.size=a.stride*u.length%p.prog.size ∧
    (u.flatMap p.prog.rules).count true%p.prog.size=a.weight*u.length%p.prog.size := by
  induction u with
  | nil => simp
  | cons q u ih =>
    rw [List.mem_cons,not_or] at h
    have e : q≠p.mark := Ne.symm h.1
    have g := ih h.2
    rw [List.flatMap_cons,List.length_append,List.count_append,List.length_cons]
    constructor
    · rw [Nat.add_mod,a.lengths _ e,g.1,←Nat.add_mod,Nat.mul_succ,Nat.add_comm]
    rw [Nat.add_mod,a.counts _ e,g.2,←Nat.add_mod,Nat.mul_succ,Nat.add_comm]

theorem Pattern.globals (s : p.Frame) (h : ¬p.reports s) :
    let n := residue p (roots p s).length
    after p (p.advance s)=roll p (after p s) a.stride n ∧
    residue p (roots p (p.advance s)).length=scale p a.weight n := by
  have g := a.aggregate (roots p s) (mt (Aligned.reports p s).mpr h)
  dsimp only
  constructor
  · rw [Aligned.sourcePhase p (p.advance s),written]
    exact transfer p _ _ _ _ g.1
  rw [roots,population,written]
  exact transfer p (originPhase p) _ _ _ g.2

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform
