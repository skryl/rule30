import Rule30.ForwardLoomBraidPulse110Local

/-! No turn selector. At every ordinary tick t start a seven-sample
vertical test at site −⌊t/2⌋. The same site is used throughout that
test. Between different tests the starting site moves west. -/
namespace Rule30.ForwardLoom.Braid.Pulse110
open Routing.Op (LeftEq)

def alarm (x : Row) (t : Nat) := marker x t (-↑(t/2))

theorem Plan.ready (p : Plan) (e : Row) (k : Nat) :
    let x := atTurn (p.board e) k
    LeftEq x ((op (p.arm k)).load (p.deck (k+1))) ∧ Holds x (p.phase k).data := by
  obtain ⟨l,h⟩ := p.runAll Phase.high.data e k
  rw [p.orbit] at h
  exact ⟨l.trans (installed p k),h⟩

theorem Plan.alarmTurn (p : Plan) (e : Row) (k : Nat) (r : Fin 18) :
    alarm (p.board e) (18*k+r.val) ↔ r.val=0 ∧ trigger p k := by
  obtain ⟨l,h⟩ := p.ready e k
  rw [←show marker (atTurn (p.board e) k) r.val (-↑(r.val/2)) ↔
    r.val=0 ∧ trigger p k from localIff (u:=p.arm k) (Routing.Op.readied (safe _) l).1 h r]
  unfold alarm marker
  apply forall_congr'
  intro i
  rw [atTurn,view_run,view,←run_add,site,←Nat.add_assoc]
  rw [show (-9:Int)*↑k+ -↑(r.val/2)= -↑((18*k+r.val)/2) by omega]

theorem Plan.alarmIff (p : Plan) (e : Row) (t : Nat) :
    alarm (p.board e) t ↔ ∃k,t=18*k ∧ trigger p k := by
  constructor
  · intro a
    have z := p.alarmTurn e (t/18) ⟨t%18,by omega⟩
    dsimp only at z
    rw [show 18*(t/18)+t%18=t by omega] at z
    obtain ⟨w,b⟩ := z.mp a
    exact ⟨t/18,by omega,b⟩
  rintro ⟨k,rfl,b⟩
  exact (p.alarmTurn e k ⟨0,by decide⟩).mpr ⟨rfl,b⟩

theorem Plan.firstAlarm (p : Plan) (e : Row) (k : Nat) (a : trigger p k)
    (h : ∀i,i<k → ¬trigger p i) :
    alarm (p.board e) (18*k) ∧ ∀t,t<18*k → ¬alarm (p.board e) t := by
  refine ⟨(p.alarmIff e _).mpr ⟨k,rfl,a⟩,?_⟩
  intro t l z
  obtain ⟨i,j,b⟩ := (p.alarmIff e t).mp z
  exact h i (by omega) b

theorem silent (e : Row) (t : Nat) : ¬alarm (normal.board e) t := by
  intro a
  obtain ⟨_,_,v⟩ := (normal.alarmIff e t).mp a
  exact Bool.false_ne_true v.1

theorem Plan.contacts (p : Plan) (e : Row) (k : Nat) :
    let x := p.board e
    let T := 18*k
    let J := site k
    ((run x (T+5) J=true ∧ run x (T+6) J=false) ↔ trigger p k) ∧
    ((run x (T+5) (J-1)=true ∧ run x (T+5) J=true) ↔ trigger p k) := by
  obtain ⟨l,h⟩ := p.ready e k
  obtain ⟨z,g⟩ := localRun (u:=p.arm k) (Routing.Op.readied (safe _) l).1 h
  have w := shortTable (p.phase k) (p.arm k) z
  dsimp only at w
  rw [←g 5 0 (by decide) (by decide),←g 6 0 (by decide) (by decide),
    ←g 5 1 (by decide) (by decide)] at w
  simp only [atTurn,view_run,view,←run_add,show site k+ -↑(0:Nat)=site k by omega,
    show site k+ -↑(1:Nat)=site k-1 by omega] at w
  exact w

end Rule30.ForwardLoom.Braid.Pulse110
