import Rule30.CouplerDriveBound

/-! The graph criterion concerns the same station for every width.
A finite patch for successively longer service times suffices. -/
namespace Rule30.Coupler.Wicket.Cell.Drive.Graph

set_option maxRecDepth 4096
set_option maxHeartbeats 420000
set_option Elab.async false

variable {n k : Nat} {a : Int} {x : Row}

def Finite (a : Int) (k : Nat) :=
  ∃x,Loaded x a ∧ Sleep x a k ∧ ∀i,a+10+↑(22*k:Nat)≤i → x i=false

theorem realize (w : Walk (layer (clock low) (22*k))) : Finite a k := by
  obtain ⟨y,v⟩ := extract ((projection _ _).mpr w)
  let z : Half := fun i => if i<22*k then y i else false
  obtain ⟨h,e⟩ := fit a z
  refine ⟨implant a z,h,?_,?_⟩
  · intro j l
    induction j using Nat.strongRecOn with
    | ind j ih =>
      have s : Sleep (implant a z) a j := fun i u => ih i u (by omega)
      have b := congrFun (couple h s (by omega : 22*j≤22*j)) 0
      have g : agrees (22*k) z y := fun i u => if_pos u
      rw [tail,Int.natCast_zero,Int.add_zero,e,cone g (by omega)] at b
      exact b.trans (v _ (by omega) (Nat.mul_mod_right _ _))
  intro i l
  rw [implant,if_neg (by omega),if_neg (by omega)]
  exact if_neg (by omega : ¬(i-(a+10)).toNat<22*k)

theorem finiteCriterion (a : Int) :
    (∃x,Loaded x a ∧ asleep x a) ↔ ∀k,Finite a k := by
  rw [waiting]
  constructor
  · intro w k
    exact realize (w _)
  intro d n
  apply Classical.byContradiction
  intro e
  obtain ⟨x,h,s,_⟩ := d (2^n)
  obtain ⟨j,l,f⟩ := forceHigh e h
  exact Bool.false_ne_true ((s j l).symm.trans f)

theorem uniform (a : Int) :
    (¬∃x,Loaded x a ∧ asleep x a) ↔
      ∃n : Nat,∀x,Loaded x a → ∃j,j<2^n ∧ run x (22*j) (a+10)=true := by
  constructor
  · rw [waiting]
    intro e
    obtain ⟨n,z⟩ := Classical.not_forall.mp e
    exact ⟨n,fun _ h => forceHigh z h⟩
  rintro ⟨n,w⟩ ⟨x,h,s⟩
  obtain ⟨j,_,f⟩ := w x h
  exact Bool.false_ne_true ((s j).symm.trans f)

theorem service (family : Nat → Net) (w : ∀j,Walk (family j))
    (d : ∀j,Filter (family (j+1)) (widen (family j))) (b : Filter (family 0) (clock low))
    (a : Int) : ∃x,Loaded x a ∧ asleep x a := by
  apply (waiting a).mpr
  exact fun n => (projection _ _).mp (b.preserve (sufficient family w d) n)

end Rule30.Coupler.Wicket.Cell.Drive.Graph
