import Rule30.WatchHeadCanalSoloEdgeData

/-! Eighteen returns before the inversion is read. The eleventh
return uses an additional three-cell connection. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll socket bridge Waiting Miss Returns visit)
open Packet (agree)

variable {x : Row} {j : Int} {b : Bool}

theorem route (h : Prefix x j 343 (source b)) :
    Prefix (run x 396) (j+36) 153 (gate (!b)) ∧
    ∀i<36,Prefix (run x (11*i)) (j+↑i) 124 (roll (source b) i) := by
  have f := follow h (toGate b)
  rw [show (widths b).length=36 by cases b <;> decide,
    show endWidth 343 (widths b)=153 by cases b <;> decide] at f
  exact ⟨f.1.shorten (by decide) (complete b),f.2⟩

theorem generated (h : Prefix x j 343 (source b)) :
    x (j+342)=b ∧ run x 396 (j+188)=(!b) := by
  have q := (route h).1.packet 152 (by decide)
  rw [show j+36+↑(152:Nat)=j+188 by omega] at q
  exact ⟨(h.packet 342 (by decide)).symm.trans (edgeBit b).1,
    q.symm.trans (edgeBit (!b)).2⟩

def side := 0x0542ff139c3f7ff2a9c7f2a
def extra := join 1 92 socket 0x227
def Rest (x : Row) (j : Int) := Miss x j ∨ Wait.Port x j 10 0x227

theorem viaSide (h : Waiting x j) (g : Wait.Port x j 10 0x227) :
    Prefix (run x 11) (j+1) 95 (join 1 92 side 3) :=
  (h.read g).forced (by decide +kernel)

theorem renew (h : Waiting x j) (g : Rest x j) :
    Waiting (run x 22) (j+2) := by
  rcases g with e|e
  · exact h.next e
  rw [show (22:Nat)=11+11 by decide,run_add,show j+2=j+1+1 by omega]
  exact (viaSide h e).forced (by decide +kernel)

def Rounds (x : Row) (j : Int) (k : Nat) :=
  (∀i<k,Waiting (run x (22*i)) (Wait.visit j i) ∧ Rest (run x (22*i)) (Wait.visit j i)) ∧
  Waiting (run x (22*k)) (Wait.visit j k)

theorem same (b : Bool) : ∀u : Fin 18,
    agree 92 (roll (source b) (2*u.val)) socket=true ∧
    (u.val≠10 → agree 92 (roll (source b) (2*u.val+1)) bridge=true) := by
  cases b <;> decide +kernel

theorem listening (h : Prefix x j 153 (gate b)) : Waiting x j :=
  h.shorten (by decide) (by cases b <;> decide +kernel)

theorem waiting (h : Prefix x j 343 (source b)) : Rounds x j 18 := by
  obtain ⟨e,f⟩ := route h
  refine ⟨?_,listening e⟩
  intro u l
  obtain ⟨a,c⟩ := same b ⟨u,l⟩
  have r : Prefix (run x (11*(2*u))) (j+↑(2*u:Nat)) 92 socket :=
    (f (2*u) (by omega)).shorten (by decide) a
  rw [show 11*(2*u)=22*u by omega,show j+↑(2*u:Nat)=Wait.visit j u by unfold Wait.visit;omega] at r
  by_cases d : u=10
  · subst u
    have y : Prefix (run x 220) (j+20) 102 extra :=
      (f 20 (by decide)).shorten (by decide) (by cases b <;> decide +kernel)
    exact ⟨r,.inr (Packet.Has.split (n:=92) (m:=10) (a:=socket) (b:=0x227) y.packet).2⟩
  have q : Prefix (run x (11*(2*u+1))) (j+↑(2*u+1:Nat)) 92 bridge :=
    (f (2*u+1) (by omega)).shorten (by decide) (c d)
  rw [show 11*(2*u+1)=22*u+11 by omega,run_add,
    show j+↑(2*u+1:Nat)=Wait.visit j u+1 by unfold Wait.visit;omega] at q
  exact ⟨r,.inl ((Wait.exactGuard r).mp q)⟩

theorem more (h : Prefix x j 153 (gate b)) : Returns x j 2 :=
  Wait.lapsOk h (by decide) (by cases b <;> decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
