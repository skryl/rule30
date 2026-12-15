import Rule30.CompassGrowthCounterRacePairTagNandWindow

/-!
An eight-site stationary alarm, checked at all times. Keep the
last two site-4 values and the previous value of warn. The same
three bits of memory work for the prefix, both terminating writes
and the infinite generated-pair control.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
open Cancel (meet)

def alarm (z : Row) (t : Nat) :=
  flash z t ∨ (∃u,t=u+1 ∧ warn (run z u)) ∨ endNow (run z t)

def first (z : Row) (t : Nat) := alarm z t ∧ ∀u<t,¬alarm z u

variable {s t n : Nat} {z : Row} {y : Bool}

theorem unlit (v : ¬flash z t) (a : ∀u≤t,Safe (run z u)) : ¬alarm z t := by
  rintro (e|⟨u,rfl,e⟩|e)
  · exact v e
  · exact (a u (by omega)).1 e
  exact (a _ (by omega)).2 e

theorem Gate.sign (g : Gate z y) :
    let r := step (pointIn z false)
    (warn r ↔ y=false) ∧ ¬endNow r := by
  obtain ⟨m,_,e,f⟩ := g.pins false
  have a := g.arrival.1 5 (by decide)
  have b := g.arrival.1 7 (by decide)
  have d := (g.pins false).2.1
  dsimp only
  rw [warn,endNow,a,b,m,d,e,f]
  generalize step (pointIn z false) 11=u
  cases y <;> cases u <;> decide +kernel

theorem changed (a : Cycle z) (h : t<13) : Safe (run (pointIn z false) t) := by
  have g := gate_of a
  by_cases l : t=0
  · have m : pointIn z false 6=false := by
      rw [pointIn,Growth.replace,if_neg (by decide),g.loaded.six]
    have d := (g.visible false).2.2
    rw [l,run]
    exact ⟨fun q => Bool.false_ne_true (m.symm.trans q.2.1),
      fun q => Bool.false_ne_true (q.2.2.2.1.symm.trans d)⟩
  by_cases u : t=1
  · rw [u]
    exact ⟨fun q => Bool.false_ne_true ((g.sign.1.mp q).symm),g.sign.2⟩
  have p := pair_safe a (t:=t) (by omega) (by omega)
  exact ⟨fun q => p ⟨q.2.2.1,q.2.2.2.1⟩,fun q => p ⟨q.2.1,q.2.2.1⟩⟩

theorem changed_first (a : Cycle z) : first (pointIn z false) 13 :=
  ⟨.inl (gate_of a).flash.1,fun _ h => unlit ((gate_of a).flash.2 _ h)
    (fun _ l => changed a (by omega))⟩

theorem erased (n : Nat) : first (field n false true) (tick n+13) := by
  have f := (short n true).2
  refine ⟨.inl f.1,fun u h => unlit (f.2 _ h) ?_⟩
  intro i l
  by_cases b : i≤tick n
  · exact early_window b
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge b)
  rw [run_add,arrives]
  exact changed ((initial n true).live rfl) (by omega)

theorem neither (n : Nat) : first (field n false false) (tick n+2) := by
  have f := (initial n false).sign
  have e : run (field n false false) (tick n+1)=step (pointIn (panel n false) false) := by
    rw [run_add,arrives];rfl
  refine ⟨.inr (.inl ⟨tick n+1,rfl,by rw [e];exact f.1.mpr rfl⟩),?_⟩
  rintro t h (v|⟨u,rfl,v⟩|v)
  · exact (short n false).2.2 _ (by omega) v
  · exact (early_window (n:=n) (x:=false) (y:=false) (t:=u) (by omega)).1 v
  by_cases a : t≤tick n
  · exact (early_window (x:=false) (y:=false) a).2 v
  rw [show t=tick n+1 by omega,e] at v
  exact f.2 v

theorem single_zero (n : Nat) : first (field n true false) (tick n+11) := by
  refine ⟨.inr (.inr ?_),fun t h => unlit ((delay n).2.2 _ (by omega)) ?_⟩
  · rw [tick_eq,Nat.add_assoc]
    exact (late_window n 17 (by decide)).2.1.mpr rfl
  intro i l
  exact original n false (by omega)

theorem endless (n t : Nat) : ¬alarm (field n true true) t := by
  apply unlit ((busy n).2 t)
  intro i _
  by_cases a : i≤tick n
  · exact early_window a
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge a)
  rw [run_add,arrives,(initial n true).same]
  exact (held_safe ((initial n true).live rfl j) (by omega)).1

theorem exact_empty (n : Nat) :
    first (code.row (input n false false)) (tick n+2) ∧
    first (code.row (input n false true)) (tick n+13) ∧
    first (code.row (input n true false)) (tick n+11) ∧
    ∀t,¬alarm (code.row (input n true true)) t := by
  simp only [encoded]
  exact ⟨neither n,erased n,single_zero n,endless n⟩

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
