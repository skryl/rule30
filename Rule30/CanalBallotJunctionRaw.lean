import Rule30.CanalBallotJunctionClock

/-! Each of three distinct generated slots can be the sole change in
a comparison copy. The chosen slot changes the entire future decision. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
open Meter.Thirteen
open Poll (post)
set_option Elab.async false

variable {x : Row} {s b : Int} {p q : Bool} {m : Nat}

theorem rawEight (x : Row) (s : Int) :
    path x s true false false=Repair.intervene x 14 (s+34) := by
  funext i
  rw [path,Repair.genuine,Repair.intervene]
  split
  · rfl
  split
  · rfl
  rw [prior,←run_add,show 19+(i-33)=i-14 by omega]
  rfl

theorem rawLate (x : Row) (s : Int) (u : Bool) :
    path x s false u (!u)=Repair.intervene x (33+Repair.lag u) (s+Repair.port u) := by
  funext i
  rw [path,Repair.oneChange,prior,branch,Gate.ordinary,←run_add x 14 19]
  rw [show (14:Nat)+19=33 by decide]
  rw [←Repair.prepend x 33]
  by_cases a : i<14
  · rw [if_pos a,if_pos (by omega)]
  rw [if_neg a]
  split
  · rw [←run_add,show 14+(i-14)=i by omega]
  rfl

def tick (j : Fin 3) := if j.val=0 then 14 else if j.val=1 then 33 else 53
def cell (j : Fin 3) : Int := if j.val=0 then 7 else if j.val=1 then 15 else 22

theorem raw (x : Row) (b : Int) (j : Fin 3) :
    Repair.intervene x (tick j) (b-cell j)=
      path x (b-41) (j.val==0) (j.val==1) (j.val==2) := by
  rcases show j=0 ∨ j=1 ∨ j=2 by omega with r|r|r
  · subst j
    rw [show b-cell 0=b-41+34 by change b-7=_;omega]
    exact (rawEight x (b-41)).symm
  · subst j
    rw [show b-cell 1=b-41+26 by change b-15=_;omega]
    exact (rawLate x (b-41) true).symm
  subst j
  rw [show b-cell 2=b-41+19 by change b-22=_;omega]
  exact (rawLate x (b-41) false).symm

theorem Seed.cause (h : Seed x (post m) p q) (a : 0<m) (j : Fin 3) :
    let y := Repair.intervene x (tick j) (post m-cell j)
    ((∃i,Cycle.alarm y i) ↔ Cycle.halt (p,q)) ∧
    (Cycle.halt (p,q) → Cycle.Miss y (1677*m+8)) := by
  dsimp only
  rw [raw]
  have e : allowed (j.val==0) (j.val==1) (j.val==2)=true := by
    revert j;decide
  have g := receiver h a e
  have z : (¬Cycle.halt (choice p q (((j.val==0) ^^ (j.val==1)) ^^ (j.val==2)))) ↔
      Cycle.halt (p,q) := by
    rw [Cycle.outcome,Cycle.outcome]
    clear g e;revert j
    cases p <;> cases q <;> decide
  exact ⟨g.1.trans z,fun v => g.2 (z.mpr v)⟩

theorem Seed.readyAgain (h : Seed x b p q) (g : ¬Cycle.halt (p,q)) (k : Nat) :
    Repair.Ready (run x (549+258*k)) (b-205-82*↑k) := by
  have r : result p q false false false=true := by
    rw [Cycle.outcome] at g
    cases p <;> cases q <;> first | rfl | exact False.elim (g rfl)
  have z := h.repair (by decide) r
  rw [genuine] at z
  rw [run_add]
  exact z.ordinary k

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
