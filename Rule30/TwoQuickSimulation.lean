import Rule30.TwoQuickProgram

/-!
Ordinary Rule 30 runs continuously. The durations in the simulation
relation select intermediate rows for the source instructions.
-/
namespace Rule30.Two.Quick
open Rule30.Quick.Islands

theorem advance {c : Config PC} {r : Row} (h : View c r) (active : ¬stopped program c) :
    ∃ t : Nat, 0<t ∧ View (Two.step program c) (run r t) ∧ Silent r t := by
  cases h with
  | start x y =>
    have h := installed x y
    rw [script] at h
    cases y with
    | zero =>
      have q := entered x 0 false
      rw [ordinary] at q
      exact ⟨240,by decide,q,h.go.1⟩
    | succ y =>
      refine ⟨60,by decide,?_,fun _ l => h.go.1 _ (by omega)⟩
      simp only [Two.step,program,source,if_neg (Nat.succ_ne_zero _)]
      exact View.first x (y+1) false (by simp [mode])
  | first x y e l =>
    have q := entered x y e
    rw [branch,l] at q
    exact ⟨180,by decide,q,(opening x y e).1⟩
  | @down r w n v a =>
    cases n with
    | zero =>
      refine ⟨240,by decide,?_,a.cross.1⟩
      have g := View.up a.cross.2
      rw [up,show w.total v=amount v w.base w.bonus from rfl,Nat.sub_self] at g
      cases v <;> simpa [Two.step,program,down,current,gain,Stock.total,amount] using g
    | succ n =>
      refine ⟨60,by decide,?_,fun _ i => a.next.1 _ (by omega)⟩
      simp [Two.step,program,down]
      exact .pay a
  | @pay r w n v a =>
    cases v with
    | true =>
      refine ⟨420,by decide,?_,fun j i => ?_⟩
      · rw [← run_add];exact paid a
      rw [← run_add];exact a.next.1 _ (by omega)
    | false =>
      refine ⟨100,by decide,?_,fun j i => ?_⟩
      · rw [← run_add];exact .pay2 a
      rw [← run_add];exact a.next.1 _ (by omega)
  | pay2 a =>
    refine ⟨100,by decide,?_,fun j i => ?_⟩
    · rw [← run_add];exact .pay3 a
    rw [← run_add];exact a.next.1 _ (by omega)
  | pay3 a =>
    refine ⟨220,by decide,?_,fun j i => ?_⟩
    · rw [← run_add];exact paid a
    rw [← run_add];exact a.next.1 _ (by omega)
  | @up r w m e v a =>
    by_cases z : amount v m e=0
    · obtain ⟨t,p,s,q⟩ := a.launch z
      refine ⟨t,p,?_,s⟩
      simp only [Two.step,program,up,if_pos z,z,Nat.sub_zero]
      exact .last q
    obtain ⟨t,l,s,_⟩ := restored a z
    refine ⟨300,by decide,?_,fun j i => s j (by omega)⟩
    simp only [Two.step,program,up,if_neg z]
    exact .restore a z
  | restore a l =>
    obtain ⟨t,d,s,q⟩ := restored a l
    refine ⟨t-300,by omega,?_,fun j i => ?_⟩
    · rw [← run_add,show 300+(t-300)=t by omega];exact q
    rw [← run_add];exact s _ (by omega)
  | @last r n p a =>
    cases n with
    | zero =>
      refine ⟨11,by decide,exit a,fun j l => ?_⟩
      rw [a.pulse]
      omega
    | succ n =>
      rw [countdown] at a
      refine ⟨240,by decide,?_,a.write.1⟩
      simp [Two.step,program]
      exact .last a.write.2
  | sink a =>
    refine ⟨1,by decide,.sink ?_,fun j _ => a j⟩
    intro t
    rw [← run_add]
    exact a _
  | stop _ => exact False.elim (active rfl)

def simulation : Realizes program watch where
  Rel := View
  finish h z := by
    cases h with
    | stop a => exact a
    | _ => contradiction
  advance := advance

theorem init (x y : Nat) :
    simulation.Rel (source x y) (encoding.row (input x y)) := by
  rw [encoded]
  exact View.start x y

theorem correct (x y : Nat) :
    Halts (Two.step program) (stopped program) (source x y) ↔
      watch.eventually (encoding.row (input x y)) :=
  simulation.correct (init x y)

theorem after_quiet {r : Row} {d : Nat} (s : Silent r d) :
    watch.eventually (run r d) ↔ watch.eventually r := by
  constructor
  · rintro ⟨t,f⟩
    exact ⟨d+t,by rw [run_add];exact f⟩
  rintro ⟨t,f⟩
  have l : d≤t := Nat.le_of_not_gt (fun l => s t l f)
  exact ⟨t-d,by rw [← run_add,show d+(t-d)=t by omega];exact f⟩

theorem redirected (x y : Nat) (e : Bool) :
    Halts (Two.step program) (stopped program) (branch x y e) ↔
      watch.eventually (changed x y e) :=
  (simulation.correct (c:=branch x y e) (x:=entry x y e) (entered x y e)).trans
    (after_quiet (opening x y e).1)

end Rule30.Two.Quick
