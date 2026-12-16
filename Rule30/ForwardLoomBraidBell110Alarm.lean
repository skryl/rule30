import Rule30.ForwardLoomBraidBell110Local

/-! One exact vertical detector without a phase selector. Start at
every tick t at site 1−⌊6t/13⌋ and stay in that column for six ticks.
It reads six lows exactly on the active arm events. -/
namespace Rule30.ForwardLoom.Braid.Bell110
open Pulse110 (Phase)
open Routing.Op (LeftEq)

def marker (x : Row) (t : Nat) (j : Int) := ∀i : Fin 6,run x (t+i.val) j=false
def alarm (x : Row) (t : Nat) := marker x t (1-↑(offset t))

theorem localIff {x y : Row} {s : Phase} (l : LeftEq x (instruction y))
    (h : Ready x s) (r : Fin 39) :
    marker x r.val (1-↑(offset r.val)) ↔ r.val=17 ∧ s=.high := by
  obtain ⟨m,n,a⟩ := emit (y:=receive.load y) l h
  obtain ⟨e,b⟩ := lateRun (s:=s) m n
  constructor
  · intro w
    cases v : early s r.val with
    | true =>
      obtain ⟨u,c⟩ := earlyRun (y:=receive.load y) l h
      exact False.elim (earlyTable s u r v (fun i g => (c _ _ g).symm.trans (w i)))
    | false =>
      rcases lateTable s _ a e r v with z|z
      · exact z
      exact False.elim (z (fun i g => (b _ _ g).symm.trans (w i)))
  rintro ⟨g,rfl⟩ i
  obtain ⟨c,z⟩ := markTable e i
  rw [g,b _ _ c,a.1 rfl]
  exact z

theorem alarmLap (s : Phase) (e : Row) (k : Nat) (r : Fin 39) :
    alarm (seed s e) (39*k+r.val) ↔ r.val=17 ∧ value s k=.high := by
  obtain ⟨l,h⟩ := runAll s e k
  rw [←localIff (l.trans installed) h r]
  unfold alarm marker
  apply forall_congr'
  intro i
  rw [atTurn,view_run,view,←run_add,site,←Nat.add_assoc]
  rw [show (-18:Int)*↑k+(1-↑(offset r.val))=1-↑(offset (39*k+r.val)) by
    unfold offset;omega]

theorem alarmIff (s : Phase) (e : Row) (t : Nat) :
    alarm (seed s e) t ↔ ∃k,t=39*k+17 ∧ missing (seed s e) k := by
  constructor
  · intro a
    have z := alarmLap s e (t/39) ⟨t%39,by omega⟩
    dsimp only at z
    rw [show 39*(t/39)+t%39=t by omega] at z
    obtain ⟨w,b⟩ := z.mp a
    exact ⟨t/39,by omega,(breakIff _ _ _).mpr b⟩
  rintro ⟨k,rfl,b⟩
  exact (alarmLap s e k ⟨17,by decide⟩).mpr ⟨rfl,(breakIff _ _ _).mp b⟩

theorem recurring (e : Row) (k : Nat) :
    alarm (seed .high e) (156*k+17) ∧
    ¬alarm (seed .high e) (156*k+56) := by
  constructor
  · rw [show 156*k+17=39*(4*k)+17 by omega]
    exact (alarmLap .high e (4*k) ⟨17,by decide⟩).mpr ⟨rfl,cycle _ _⟩
  intro z
  rw [show 156*k+56=39*(4*k+1)+17 by omega] at z
  have h := ((alarmLap .high e (4*k+1) ⟨17,by decide⟩).mp z).2
  rw [value,cycle] at h
  contradiction

end Rule30.ForwardLoom.Braid.Bell110
