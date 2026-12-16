import Rule30.CyclicScanHornAlarm

/-! One genuine Simulation relation for the full infinite family. A single elementary source deletion corresponds to 12,287 Rule 30 ticks. The detector is quiet throughout every nonterminal interval. -/
namespace Rule30.CyclicScan.Horn
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
set_option Elab.async false

def Related (c : CTS.Config program) (x : Row) : Prop :=
  ∃(p q : Nat) (a b : Bool) (y : Row) (k : Nat),
    Ready y p q a b ∧ c=source (input p q a b) k ∧ x=run y (period*k)

theorem starts {x : Row} {p q : Nat} {a b : Bool} (g : Ready x p q a b) :
    Related (start (input p q a b)) x :=
  ⟨p,q,a,b,x,0,g,rfl,rfl⟩

theorem later (v : List Symbol) (k : Nat) : source v (k+1)=CTS.next (source v k) := by
  rw [source,joinSteps,←source]
  rfl

def simulation : Simulation (CTS.next (p:=program)) CTS.halted detector where
  Rel := Related
  finish := by
    rintro c x ⟨p,q,a,b,y,k,g,rfl,rfl⟩ done
    obtain ⟨u,l⟩ := (empty _ _ _ _ _).mp done
    have h : signal p q a b (tick k+952) :=
      ⟨k,rfl,(ended _ _ _ _ _).mpr ⟨u,by omega⟩⟩
    refine ⟨tick k+952-period*k,?_⟩
    rw [←run_add,show period*k+(tick k+952-period*k)=tick k+952 by unfold period tick;omega]
    exact (g.alarm _).2.mpr h
  advance := by
    rintro c x ⟨p,q,a,b,y,k,g,rfl,rfl⟩ live
    refine ⟨period,by decide,⟨p,q,a,b,y,k+1,g,(later _ _).symm,?_⟩,?_⟩
    · rw [←run_add,Nat.mul_succ]
    intro t l fired
    rw [←run_add] at fired
    obtain ⟨j,f,u⟩ := (g.alarm _).2.mp fired
    obtain ⟨v,w⟩ := (ended _ _ _ _ _).mp u
    apply live
    rw [empty]
    exact ⟨v,by unfold period tick at *;omega⟩

theorem Ready.correct {x : Row} {p q : Nat} {a b : Bool} (g : Ready x p q a b) :
    Halts CTS.next CTS.halted (start (input p q a b)) ↔ detector.eventually x :=
  simulation.correct (starts g)

theorem Ready.fires {x : Row} {p q : Nat} {a b : Bool} (g : Ready x p q a b) :
    detector.eventually x ↔ a=false := by
  rw [←g.correct]
  constructor
  · rintro ⟨k,h⟩
    exact ((empty p q a b k).mp h).1
  intro e
  exact ⟨_,(empty p q a b _).mpr ⟨e,Nat.le_refl _⟩⟩

end Rule30.CyclicScan.Horn
