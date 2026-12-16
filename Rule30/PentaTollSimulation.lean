import Rule30.PentaTollReports

/-! Each source step has a positive simulation time. The first
step of the pair takes one tick. The second ends at the next
turn or at the current turn's actual alarm. -/
namespace Rule30.Penta.Toll.Source
open Rule30.Penta.Splice.Chime (Source)
open Rule30.HiddenTile.Holly.Home (period)
open CTS (Config halted)
set_option Elab.async false
variable {u : Source} {d : Bool} {i j : Nat} {x : Row}

inductive Rel (u : Source) : Config u.program → Row → Prop
  | first {d i} (h : u.Clear d i) :
      Rel u (u.atStep d (2*i)) (run (board u d) (period*i))
  | second {d i} (h : u.Clear d i) :
      Rel u (u.atStep d (2*i+1)) (run (board u d) (period*i+1))
  | endPair {d i} (h : u.Clear d i) (q : u.ring d i=true) :
      Rel u (u.atStep d (2*(i+1))) (run (board u d) (anchor i))

theorem early (h : u.Clear d i) (e : j<11235) :
    ¬plate.fires (run (board u d) (period*i+j)) := by
  rw [spatial]
  rintro ⟨k,g,r⟩
  obtain ⟨a,b,z⟩ := ((u.empty d _).mp r)
  rw [h a (by unfold anchor period at g;omega)] at z
  contradiction

theorem current {a : Config u.program} (h : Rel u a x) :
    halted a ↔ plate.fires x := by
  cases h with
  | first h =>
    have v := (heads h).1
    exact ⟨fun e => by unfold halted at e;rw [e] at v;contradiction,
      fun g => False.elim (early h (j:=0) (by decide) g)⟩
  | second h =>
    have v := (heads h).2
    exact ⟨fun e => by unfold halted at e;rw [e] at v;contradiction,
      fun g => False.elim (early h (j:=1) (by decide) g)⟩
  | endPair _ _ => exact (rings ..).symm

theorem advance {a : Config u.program} (r : Rel u a x) (l : ¬halted a) :
    ∃k : Nat,0<k ∧ Rel u (CTS.next a) (run x k) ∧ ∀j,j<k → ¬plate.fires (run x j) := by
  cases r with
  | @first d i h =>
    refine ⟨1,by decide,?_,?_⟩
    · rw [←run_add,←Splice.Chime.Source.nextAt]
      exact .second h
    intro j g
    rw [←run_add]
    exact early h (by omega)
  | @second d i h =>
    rw [←Splice.Chime.Source.nextAt,show 2*i+1+1=2*(i+1) by omega]
    cases q : u.ring d i with
    | true =>
      refine ⟨11234,by decide,?_,?_⟩
      · rw [←run_add,show period*i+1+11234=anchor i by unfold anchor;omega]
        exact .endPair h q
      intro j g
      rw [←run_add,Nat.add_assoc]
      exact early h (by omega)
    | false =>
      have b : u.Clear d (i+1) := by
        intro k g
        by_cases e : k=i
        · rw [e,q]
        exact h _ (by omega)
      refine ⟨69536,by decide,?_,?_⟩
      · rw [←run_add,show period*i+1+69536=period*(i+1) by unfold period;omega]
        exact .first b
      intro j g
      rw [←run_add,spatial]
      rintro ⟨k,e,z⟩
      obtain ⟨a,m,w⟩ := (u.empty d _).mp z
      rw [b a (by unfold anchor period at e;omega)] at w
      contradiction
  | @endPair d i h q => exact False.elim (l ((u.empty d _).mpr ⟨i,by omega,q⟩))

def simulation (u : Source) : Simulation (@CTS.next u.program) halted plate where
  Rel := Rel u
  finish := fun h g => ⟨0,(current h).mp g⟩
  advance := advance

theorem initialized (u : Source) (d : Bool) :
    (simulation u).Rel (u.start d) ((encoding u).row [d]) := by
  rw [built]
  exact Rel.first (i:=0) (d:=d) (fun _ h => by omega)

end Rule30.Penta.Toll.Source
