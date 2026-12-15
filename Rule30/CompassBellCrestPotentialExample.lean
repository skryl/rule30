import Rule30.CompassBellCrestPotentialIncludes

/-!
An unequal table requiring a nonlinear phase potential. Its silent
seed doubles forever. Moving the same input one over by one slot
raises both alarms in the second generated pass.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential.Turn
open Pulse (Word)
open Plan (Target)
open Aligned (frame Before First)
open Ribbon (trigger)

def target : Target where
  prog := ⟨4,by decide,fun i =>
    if i.val=3 then [] else if i.val=1 then [true] else [true,false,true,false]⟩
  mark := ⟨3,by decide⟩
  width := 4
  expands := by decide
  fits := by decide

def law : Law target where
  weight i := if i.val%2=0 then 0 else i.val
  φ i := ⟨i.val/2,by have g : i.val<4 := i.isLt;change _<4;omega⟩
  lengths := by decide
  balance := by decide

def quiet : Word := [true,false]
def active : Word := [false,true]
def Good (z : Edge target) := z.1.val%2=0 ∧ z.2.val=2
def Group (u : List (Edge target)) := ∀ z∈u, Good z

theorem unaligned : ¬Aligned.Fits target := by
  intro h
  have e := h ⟨1,by decide⟩ (by decide)
  revert e;decide

theorem uneven : ¬Nonempty (Uniform.Pattern target) := by
  rintro ⟨a⟩
  have u := (a.lengths ⟨0,by decide⟩ (by decide)).trans
    (a.lengths ⟨1,by decide⟩ (by decide)).symm
  revert u;decide

private theorem increment (a : Law target) (r : target.Phase) :
    a.φ (Aligned.shift target r 1) = Aligned.shift target (a.φ r) (a.weight r) := by
  let q : target.Phase := ⟨1,by decide⟩
  have h : q≠target.mark := by decide
  have b : Aligned.shift target r 1=Aligned.shift target r (a.weight q) :=
    same r (a.lengths q h)
  rw [b,←a.balance q h r];rfl

/-- Even allowing a freely chosen marked weight, there is no
constant slope for successive potential values. -/
theorem nonlinear (a : Law target) :
    ¬∃ k,∀ r,a.φ (Aligned.shift target r 1)=Aligned.shift target (a.φ r) k := by
  rintro ⟨k,h⟩
  have g (r : target.Phase) : a.weight r%4=k%4 := by
    have e := congrArg Fin.val ((increment a r).symm.trans (h r))
    change ((a.φ r).val+a.weight r)%4=((a.φ r).val+k)%4 at e
    omega
  have u := (a.lengths ⟨0,by decide⟩ (by decide)).trans (g _)
  have v := (a.lengths ⟨1,by decide⟩ (by decide)).trans (g _)
  have t := u.trans v.symm
  revert t;decide

private theorem branch (z : Edge target) (h : Good z) :
    (law.children (law.bias quiet) z).length=2 ∧
      Group (law.children (law.bias quiet) z) := by
  rcases z with ⟨q,r⟩
  unfold Good at h
  unfold Group Good
  revert h
  revert q r
  decide +kernel

theorem growth (u : List (Edge target)) (h : Group u) :
    (u.flatMap (law.children (law.bias quiet))).length=2*u.length ∧
      Group (u.flatMap (law.children (law.bias quiet))) := by
  induction u with
  | nil => exact ⟨rfl,fun _ l => by contradiction⟩
  | cons z u ih =>
    have g := branch z (h z (.head _))
    have b := ih (fun y l => h y (.tail _ l))
    rw [List.flatMap_cons,List.length_append,g.1,b.1,List.length_cons,Nat.mul_succ]
    refine ⟨by omega,?_⟩
    intro y l
    rcases List.mem_append.mp l with e|e
    · exact g.2 y e
    exact b.2 y e

theorem safe (s : target.Frame) (h : Group (law.nodes s)) : ¬target.reports s := by
  intro m
  obtain ⟨z,l,e⟩ := (law.report s).mp m
  have u := (h z l).1
  rw [e] at u
  revert u;decide

def current (d : Nat) := frame target (target.start quiet) d

theorem grows (d : Nat) :
    (law.nodes (current d)).length=2^d ∧ Group (law.nodes (current d)) ∧
      law.Ready (law.bias quiet) (current d) := by
  induction d with
  | zero =>
    refine ⟨rfl,?_,(law.initial quiet).1⟩
    change Group [(⟨0,by decide⟩,⟨2,by decide⟩)]
    intro z l
    rw [List.mem_singleton] at l
    subst z
    unfold Good;decide
  | succ d ih =>
    have g := growth _ ih.2.1
    have e := law.step _ _ ih.2.2 (safe _ ih.2.1)
    rw [show current (d+1)=target.advance (current d) from Aligned.more ..,
      e.2,Nat.pow_succ,Nat.mul_comm]
    rw [ih.1] at g
    exact ⟨g.1,g.2,e.1⟩

theorem doubles (d : Nat) :
    (Plan.erase (current d).cells).count true=2^d ∧ ¬target.reports (current d) := by
  have g := grows d
  refine ⟨?_,safe _ g.2.1⟩
  have b := g.1
  simp only [Law.nodes,Law.paintLength,Aligned.roots,Uniform.population] at b
  exact b

theorem silent :
    ¬trigger.eventually (law.deck.code.row quiet) ∧
    ¬Relay.alarm.eventually (law.deck.code.row quiet) := by
  have h : ¬Halts CTS.next target.marked (CTS.initial target.prog quiet) := by
    rw [←target.source_start,target.reach_iff]
    rintro ⟨d,m⟩
    exact (doubles d).2 m
  exact ⟨mt (law.exact quiet).1.mp h,mt (law.exact quiet).2.mp h⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential.Turn
