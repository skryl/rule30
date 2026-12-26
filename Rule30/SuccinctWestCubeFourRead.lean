import Rule30.SuccinctWestCubeFour

/-! Two decision dates at the same five stationary cells. The first
failed triple reports immediately. If all three pass and the target
bit fails, the same detector first fires ten ticks later. -/
namespace Rule30.Succinct.West.Wave.Cube.Four
open Transport
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Dock (alarm fires)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
attribute [local irreducible] Rule30.run

def miss := seed true true true false
def held (_ : Nat) := miss

theorem turns : Loop 26 25 1 held := by unfold Loop;decide +kernel

def waiting := evolve (pulse 26 25 miss) 65

theorem dates :
    (∀j : Fin 10,¬∀i : Fin 5,(evolve waiting j.val).testBit (10-j.val+i.val)=false) ∧
    ∀i : Fin 5,(evolve waiting 10).testBit i.val=false := by
  decide +kernel

variable {x : Row} {k : Nat} {u v e q : Bool}

theorem sample (h : Ready x k true true true false) (j i : Nat) (l : j≤10) (z : i<5) :
    run x (date k+j) ↑i=(evolve waiting j).testBit (10-j+i) := by
  have r := cruise h (by decide) turns rfl (32*k)
  rw [show date k+j=536*1*(32*k)+(65+j) by unfold date;omega,run_add,
    waiting,miss,←Dock.evolve_add,←probe r (by decide) _ _ (by omega)]
  congr 1
  unfold left date
  omega

theorem delayed (h : Ready x k true true true false) : First x (date k+10) := by
  constructor
  · intro t l
    by_cases b : t<date k
    · exact quiet (triple h) t b
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt b)
    rw [fires]
    intro a
    apply dates.1 ⟨j,by omega⟩
    intro i
    exact (sample h j i.val (by omega) i.isLt).symm.trans (a i.val i.isLt)
  rw [fires]
  intro i l
  have q := sample h 10 i (by decide) l
  rw [Nat.sub_self,Nat.zero_add] at q
  exact q.trans (dates.2 ⟨i,l⟩)

def arrival (k : Nat) (u v e : Bool) := if u && v && e then date k+10 else date k

theorem first (h : Ready x k u v e q) (a : (u && v && e && q)=false) :
    First x (arrival k u v e) := by
  by_cases b : (u && v && e)=true
  · rw [arrival,if_pos b]
    rw [b,Bool.true_and] at a
    simp only [Bool.and_eq_true] at b
    rcases b with ⟨⟨rfl,rfl⟩,rfl⟩
    subst q
    exact delayed h
  rw [arrival,if_neg b]
  exact Cube.first (triple h) (Bool.eq_false_iff.mpr b)

theorem nand (k : Nat) (u v e q : Bool) :
    (alarm.eventually (board k u v e q) ↔ (u && v && e && q)=false) ∧
    ((u && v && e && q)=false → First (board k u v e q) (arrival k u v e)) := by
  have h := first (launch k u v e q)
  refine ⟨⟨?_,fun a => ⟨_,(h a).2⟩⟩,h⟩
  rintro ⟨t,f⟩
  cases u <;> cases v <;> cases e <;> cases q <;> try rfl
  rw [idle] at f
  exact False.elim (Dock.dark 77 t f)

end Rule30.Succinct.West.Wave.Cube.Four
