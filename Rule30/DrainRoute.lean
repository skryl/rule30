import Rule30.DrainPass

/-! Positive-length paths between checkpoints in the binary system.
On each intermediate pop the tape is nonempty, is not the singleton
one, and cannot fire the last instruction on a one. -/
namespace Rule30.Drain.Machine
variable {S A : Type} {m : Machine S A}

def Route (a b : CTS.Config m.program) := ∃ n>0, Safe a b n

theorem Route.join {a b c : CTS.Config m.program} (h : Route a b) (g : Route b c) :
    Route a c := by
  obtain ⟨_,p,f⟩ := h
  obtain ⟨_,_,r⟩ := g
  exact ⟨_,Nat.add_pos_left p _,f.then r⟩

theorem route {s t : S} {v : List A} (e : m.choose s v=some t) :
    Route (m.input s v) (m.input t (m.out s 0 v)) := by
  obtain ⟨a,p,f⟩ := m.batch s v
  rw [e,result_data,dest] at f
  exact ⟨a,p,f⟩

end Rule30.Drain.Machine

namespace Rule30.Drain
open Plan (Target)
open Machine (Route route)
variable (p : Target) (q : p.Phase)

abbrev state (j : Job) (v : Tape) := (machine p).input (j,q) v

theorem parity_stop (v : Tape) (h : marks v%2=1) :
    Route (state p q .check v) (machine p).terminal := by
  apply Machine.Stops.final
  apply Machine.Stops.stop
  rw [branch]
  exact if_pos h

theorem parity_continue (v : Tape) (h : marks v%2≠1) :
    Route (state p q .check v) (state p q .timer ((machine p).out (.check,q) 0 v)) := by
  apply route
  rw [branch]
  exact if_neg h

theorem timer_one (v : Tape) (h : active v%2=1) :
    Route (state p q .timer v) (state p q .compute ((machine p).out (.timer,q) 0 v)) := by
  apply route
  rw [branch]
  exact if_pos h

theorem timer_even (v : Tape) (h : active v%2≠1) :
    Route (state p q .timer v) (state p q .check ((machine p).out (.timer,q) 0 v)) := by
  apply route
  rw [branch]
  exact if_neg h

theorem compute (v : Tape) :
    Route (state p q .compute v)
      (state p (move p q (bits v).length) .check ((machine p).out (.compute,q) 0 v)) := by
  apply route
  rw [branch]
  simp only [switch,count,data_count]

end Rule30.Drain
