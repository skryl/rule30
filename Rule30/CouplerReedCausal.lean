import Rule30.CouplerReedTrial
import Rule30.CouplerReedFuseResult

/-! Two one-site causal tests and all sixteen reassignments of the
contact pair. Each test uses a separate copy of the physical run. -/
namespace Rule30.Coupler.Reed
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open QueueVeto.Contact (Onset)
open Copper
open Loop (Setup evolve)
open Flag (span entry roof pos medium rank header offset lag pin)
open Ruler (frame)
open DoubleTape (Returns)
open Duo (active negative)
open Fuse (start plate)
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

variable (q : Setup) (a b : Bool) (m : 2^600∣q.w)

include m

private theorem waitUntil (t : Nat) (l : t<span q+978) : ¬report (start q a b) t := by
  by_cases h : active a b
  · exact (fuseFirst q a b m h).1.2 t l
  obtain ⟨rfl,rfl⟩ := negative h
  exact (fuseNever q m t).1

theorem raise :
    let x := start q true true
    let D := span q+2
    let y := Fuse.forceHigh (run x D)
    run x D 29=false ∧ y 29=true ∧ (∀i≠29, y i=run x D i) ∧
    Onset (sees (trial x D y)) (span q+978) := by
  let x := start q true true
  let D := span q+2
  let y := Fuse.forceHigh (run x D)
  have l : Nand.Wire (run x D) 0 := by
    rw [show x=start q true true from rfl,show D=span q+2 from rfl,run_add,
        Fuse.idle q m,Fuse.restored]
    exact (Fuse.ready _ _ _).compute.1
  have h : ∀i≠29, y i=run x D i := fun _ p => if_neg p
  have v : y 29=true := if_pos rfl
  obtain ⟨r,p⟩ := (l.free (y:=y) (fun i z => h i (by omega)) v).fire v
  refine ⟨Fuse.wire q true true m,v,h,?_⟩
  exact trialFirst (D:=D) (fun t z => waitUntil q true true m t (by unfold D at z;omega))
    (fun i z => h i (by omega)) (fun _ _ => rfl) r p (by decide) (by decide)

theorem veto (t : Nat) (l : t≤span q+981) :
    let x := start q a b
    let D := span q+43
    ¬sees (trial x D (Nand.cut (run x D) 0)) t := by
  let x := start q a b
  let D := span q+43
  let y := Nand.cut (run x D) 0
  let z := Nand.cut (run (plate q.k a b) 43) 0
  have e : ∀u≤938,run y u (-287)=run z u (-287) := by
    intro u k
    apply light_cone
    intro i f _
    dsimp only [x,y,z,D,Nand.cut]
    rw [Fuse.launched q a b m _ _ (by omega)]
  have g := (Fuse.ready q.k a b).veto.2
  exact trialQuiet (D:=D) (fun t s => waitUntil q a b m t (by unfold D at s;omega))
    (fun i s => (Nand.cut_at _ _).2 i (by omega)) e g.1 g.2.1 (by unfold D;omega)

theorem retarget (u v : Bool) (t : Nat) (l : t≤span q+978) :
    let x := start q a b
    let D := span q
    sees (trial x D (Fuse.retarget (run x D) u v)) t ↔ t=span q+978 ∧ active u v := by
  let x := start q a b
  let y := Fuse.retarget (run x (span q)) u v
  have h : ∀i≤0, y i=run x (span q) i := by
    intro i z
    unfold y
    rw [Fuse.retarget,if_neg (by omega),if_neg (by omega)]
  have e : ∀j≤978, run y j (-287)=run (plate q.k u v) j (-287) := by
    intro j r
    exact light_cone fun i f _ => Fuse.trial q a b m u v _ (by omega)
  have g : ∀t<span q+13, ¬report x t := fun t f => waitUntil q a b m t (by omega)
  by_cases k : active u v
  · obtain ⟨r,s⟩ := (Fuse.ready q.k u v).fire k
    have f := trialFirst g h e r s (by decide) (by decide)
    constructor
    · intro w
      exact ⟨Nat.le_antisymm l (Nat.le_of_not_gt (fun z => f.2 t z w)),k⟩
    rintro ⟨rfl,_⟩
    exact f.1
  obtain ⟨rfl,rfl⟩ := negative k
  have z := Fuse.ready q.k true true
  exact iff_of_false (trialQuiet g h e z.1 z.lock.1 l) (fun w => k w.2)

end Rule30.Coupler.Reed
