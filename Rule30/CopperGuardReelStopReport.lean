import Rule30.CopperGuardReelStopCancel

/-! The first lost pulse has one of three meanings. Its residue
modulo three distinguishes the cancel pulse from either data hit. -/
namespace Rule30.Copper.GuardReel
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000
open GuardReed
open Packet (Has evolve)
open Plan.Packed (join)

namespace Stop

open Coupler
variable {x : Row} {A : Int} {a b : Bool} {T t : Nat}

theorem Gate.samples (g : Gate x A a b) :
    (Wicket.Ready (run x (13+8)) (A-7) ∧ run x (13+8) (A-4)=b) ∧
    (b=true → Wicket.Ready (run x (13+19)) (A-7) ∧ run x (13+19) (A-4)=a) ∧
    (b=true → a=true → Wicket.Ready (run x (13+30)) (A-7) ∧ run x (13+30) (A-4)=false) := by
  have y := sample g.head
  rw [g.read,Bool.not_not] at y
  refine ⟨y,?_,?_⟩
  · intro u
    subst b
    obtain ⟨v,z⟩ := secondHead g
    rw [←run_add] at v z
    have r := sample v
    rw [z,Bool.not_not] at r
    exact r
  intro u v
  subst b a
  obtain ⟨q,z⟩ := cancelHead g
  rw [←run_add,←run_add] at q z
  have r := sample q
  rw [z,Bool.not_true] at r
  exact r

def arrival (d : Nat) (a b : Bool) := d+11*turn a b

theorem Gate.report (g : Gate (run x T) A a b) (f : Fits (T+13) A) :
    Column.Heartbeat.breaks x (arrival (due (T+13) A) a b) := by
  have h := rest g.head
  have v := closed g
  rw [←run_add] at h v
  exact (receiver f h).mpr v

theorem Gate.unique (g : Gate (run x T) A a b) (f : Fits (T+13) A) :
    Column.Heartbeat.breaks x t ↔ t=arrival (due (T+13) A) a b := by
  have h := rest g.head
  rw [←run_add] at h
  have v := armed f h
  constructor
  · intro e
    have u := ((Column.Heartbeat.first_miss v).mp e).unique
      ((Column.Heartbeat.first_miss v).mp (g.report f))
    omega
  rintro rfl
  exact g.report f

theorem phase {d : Nat} (h : d%3=1) :
    (arrival d a b%3≠2 ↔ (a && b)=false) := by
  cases a <;> cases b <;> simp only [arrival,turn] <;> simp <;> omega

end Stop

end Rule30.Copper.GuardReel
