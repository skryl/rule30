import Rule30.CompassBellCrestUniformRoll

/-!
Each one has a four-residue record. Its successors and their order
are completely determined by this record and the fixed program.
The global phase may drift and the number of ones may grow.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform.Pattern
open Plan (Target)
open Aligned (roots after colours originPhase residue)

variable {p : Target} (a : Pattern p)

def children (z : Key p) :=
  label p (roll p z.stop a.stride z.total) (scale p a.weight z.total)
    (scale p a.weight z.rank)
    (colours p (roll p z.stop a.stride z.rank) (p.prog.rules z.q))

theorem suffix (r n j : p.Phase) (u : List p.Phase) (h : p.mark∉u) :
    label p (roll p r a.stride n) (scale p a.weight n) (scale p a.weight j)
      (colours p (roll p r a.stride j) (u.flatMap p.prog.rules))=
    (label p r n j u).flatMap a.children := by
  induction u generalizing j with
  | nil => rfl
  | cons q u ih =>
    rw [List.mem_cons,not_or] at h
    have e : q≠p.mark := Ne.symm h.1
    have f : Aligned.shift p (scale p a.weight j) ((p.prog.rules q).count true)=
        scale p a.weight (p.inc j) :=
      Uniform.step p _ _ _ _ (a.counts q e)
    rw [List.flatMap_cons,Aligned.split,labels,population,f,
      Uniform.step p _ _ _ _ (a.lengths q e),ih _ h.2,label,List.flatMap_cons]
    rfl

theorem map (s : p.Frame) (h : ¬p.reports s) :
    records p (p.advance s)=(records p s).flatMap a.children := by
  have g := a.globals s h
  have f := a.suffix (after p s) (residue p (roots p s).length) (originPhase p)
    (roots p s) (mt (Aligned.reports p s).mpr h)
  rw [zero,show scale p a.weight (originPhase p)=originPhase p from zero p _ _] at f
  simp only [records,g.1,g.2]
  rw [←written] at f
  exact f

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform.Pattern
