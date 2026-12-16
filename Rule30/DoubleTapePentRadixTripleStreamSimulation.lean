import Rule30.DoubleTapePentRadixTripleStreamTag

/-! Full cyclic tag simulation on the literal input 1 and a second
start at its first command, where 0 and 1 differ in a single site. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
open Ivy.Fifo (line)
open Hub (first)

variable {p : Schedule} {d : Nat} {x : Row}

def Related (a : p.Repeats d) (c : CTS.Config (p.source d a.1)) (x : Row) :=
  ∃z k,Installed z p ∧ c=Ivy.Fifo.config (p.source d a.1) [true] k ∧ x=orbit z k

def simulation (a : p.Repeats d) :
    Simulation (@CTS.next (p.source d a.1)) (@CTS.halted (p.source d a.1)) detector where
  Rel := Related a
  finish := by
    rintro _ _ ⟨z,k,g,rfl,rfl⟩ h
    refine ⟨965,?_⟩
    rw [orbit,←run_add]
    exact (g.alarm a _).2.mpr ⟨k,rfl,h⟩
  advance := by
    rintro _ _ ⟨z,k,g,rfl,rfl⟩ h
    refine ⟨period,by decide,⟨z,k+1,g,(Ivy.Fifo.config.succ _ _ _).symm,?_⟩,?_⟩
    · rw [orbit,orbit,Nat.mul_succ,run_add]
    intro j l b
    rw [orbit,←run_add,(g.alarm a _).2] at b
    obtain ⟨r,e,q⟩ := b
    have u : k=r := by unfold anchor period at *;omega
    exact h (u.symm ▸ q : line (p.source d a.1) [true] k=[])

theorem domain (a : p.Repeats d) :
    ∃e : Encoding,(simulation a).Rel (CTS.initial _ [true]) (e.row [true]) := by
  obtain ⟨e,g⟩ := installation a
  exact ⟨e,e.row [true],0,g,rfl,rfl⟩

theorem Installed.command (s : Installed x p) (m : Nat) :
    Commands.Issued (run (orbit x (3*m)) 60242) 4289 (link (link (more p m))) (p.live m) := by
  have t := (s.start m).first.issue
  rw [(Pair.digits _ _ _).1] at t
  exact t

theorem Visit.endpoint {i : Value} {y : Row} {g : Gate} {q : Data}
    (v : Visit x i g q y) (z : Hub.third i=false) (h : Bool) :
    Packet (run (changed x h) 9295) y (store g h q.1 q.2) :=
  (v.branch z h).2.2.2.2.2

theorem Installed.choose (s : Installed x p) (m : Nat) (h : Bool) :
    Carry (run (changed (orbit x (3*m)) h) 9295) p m
      (h && p.u m) (h && p.v m) (h && p.test m) := by
  have t := (s.start m).endpoint (Pair.digits (p.live m) false false).2.2 h
  unfold store at t
  exact Burst.carry t

theorem Installed.same (s : Installed x p) : changed x true=run x 60242 := by
  have e := (s.start 0).first.same
  rw [(Pair.digits _ _ _).1,Schedule.live] at e
  exact e

theorem Installed.head (s : Installed x p) (b : Bool) :
    Station.Ready (run (changed x b) 9295) p.operations 1 (store p.table b (p.u 0) (p.v 0)) :=
  (s.choose 0 b).station

def Enter (a : p.Repeats d) (c : CTS.Config (p.source d a.1)) (z : Row) :=
  ∃x b,Installed x p ∧ z=changed x b ∧ c=CTS.initial _ [b]

def switched (a : p.Repeats d) :
    Simulation (@CTS.next (p.source d a.1)) (@CTS.halted (p.source d a.1)) detector where
  Rel c z := Enter a c z ∨ (simulation a).Rel c z ∨ (CTS.halted c ∧ detector.fires (run z 965))
  finish := by
    rintro _ _ (⟨x,b,g,rfl,rfl⟩|u|⟨_,s⟩) h
    · cases h
    · exact (simulation a).finish u h
    exact ⟨965,s⟩
  advance := by
    rintro _ _ (⟨x,b,g,rfl,rfl⟩|u|⟨v,_⟩) h
    · refine ⟨9295,by decide,?_,?_⟩
      · cases b
        · have q := g.head false
          simp [store] at q
          exact .inr (.inr ⟨rfl,q.round.shows⟩)
        apply Or.inr
        apply Or.inl
        refine ⟨x,1,g,rfl,?_⟩
        rw [g.same,←run_add]
        rfl
      intro t l f
      exact Station.Ready.before (g.head b) (by decide) l (confirmed f)
    · obtain ⟨r,l,w,q⟩ := (simulation a).advance u h
      exact ⟨r,l,.inr (.inl w),q⟩
    exact (h v).elim

theorem Installed.correct (g : Installed x p) (a : p.Repeats d) (b : Bool) :
    Halts CTS.next CTS.halted (CTS.initial (p.source d a.1) [b]) ↔
      detector.eventually (changed x b) :=
  (switched a).correct (.inl ⟨x,b,g,rfl,rfl⟩)

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
