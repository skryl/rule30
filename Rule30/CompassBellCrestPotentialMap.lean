import Rule30.CompassBellCrestPotentialBase

/-!
The next starting phase minus the potential of the current one
stays constant. The same invariant is valid at each prefix of a
silent pass. Its value is fixed by a single initial residue scan.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential.Law
open Plan (Target)
open Pulse (Word)
open Aligned (colours after roots residue originPhase)

variable {p : Target} (a : Law p) (e : p.Phase)

def tags (w : Word) := colours p (originPhase p) w
def start (w : Word) := a.paint (residue p w.length) (tags (p:=p) w)
def bias (w : Word) :=
  let r := residue p w.length
  minus (Aligned.shift p r (charge a.weight (tags (p:=p) w))) (a.φ r)

theorem initial (w : Word) :
    a.Ready (a.bias w) (p.start w) ∧ a.nodes (p.start w)=a.start w := by
  simp only [Ready,nodes,Aligned.sourcePhase,roots,Plan.Target.start,Plan.erase_pack,originPhase,
    start,bias,tags,residue,restore,and_self]

theorem sum (u : List p.Phase) (h : p.mark∉u) :
    (u.flatMap p.prog.rules).length%p.prog.size=charge a.weight u%p.prog.size := by
  induction u with
  | nil => rfl
  | cons q u ih =>
    rw [List.mem_cons,not_or] at h
    rw [List.flatMap_cons,List.length_append,Nat.add_mod,a.lengths q (Ne.symm h.1),
      ih h.2,←Nat.add_mod]
    rfl

private theorem plus (x y : List p.Phase) :
    charge a.weight (x++y)=charge a.weight x+charge a.weight y := by
  have add (u v : List Nat) : (u++v).sum=u.sum+v.sum := by
    induction u with
    | nil => simp
    | cons b u ih => rw [List.cons_append,List.sum_cons,ih,List.sum_cons,Nat.add_assoc]
  rw [charge,charge,charge,List.map_append,add]

theorem expand (r : p.Phase) (u : List p.Phase) (h : p.mark∉u) :
    let v := colours p r (u.flatMap p.prog.rules)
    Aligned.shift p (a.φ r) (charge a.weight v)=a.φ (Aligned.shift p r (charge a.weight u)) ∧
    a.paint (Aligned.shift p e (a.φ r).val) v=(a.paint r u).flatMap (a.children e) := by
  induction u generalizing r with
  | nil =>
    simp only [List.flatMap_nil,colours,show charge a.weight []=0 from rfl,
      Aligned.still p _ 0 (Nat.zero_mod _),paint,and_self]
  | cons q u ih =>
    rw [List.mem_cons,not_or] at h
    have b := a.balance q (Ne.symm h.1) r
    specialize ih (Aligned.shift p r (a.weight q)) h.2
    dsimp only at ih ⊢
    rw [List.flatMap_cons,Aligned.split,same r (a.lengths q (Ne.symm h.1)),plus,add,b,
      show charge a.weight (q::u)=a.weight q+charge a.weight u from rfl,add,
      paintAppend,move,b,ih.1,ih.2,paint,List.flatMap_cons]
    exact ⟨rfl,rfl⟩

theorem step (s : p.Frame) (f : a.Ready e s) (h : ¬p.reports s) :
    a.Ready e (p.advance s) ∧ a.nodes (p.advance s)=(a.nodes s).flatMap (a.children e) := by
  have b := mt (Aligned.reports p s).mpr h
  have g := a.expand e (after p s) (roots p s) b
  have r : after p (p.advance s)=Aligned.shift p e (a.φ (after p s)).val := by
    rw [Aligned.sourcePhase p (p.advance s),Uniform.written,f]
    exact same _ (a.sum _ b)
  have v : roots p (p.advance s)=colours p (after p s) ((roots p s).flatMap p.prog.rules) := by
    rw [←Uniform.written];rfl
  dsimp only at g
  rw [Ready,nodes,r,v,move e (a.φ (after p s)),g.1,g.2]
  rw [f]
  exact ⟨rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential.Law
