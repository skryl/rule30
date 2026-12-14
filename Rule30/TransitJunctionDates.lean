import Rule30.TransitJunctionRun
import Rule30.TransitJunctionEarly

/-!
Establish the order of computation, the real passage of the scan,
and the later reads of the results. All dates here are absolute
ticks on the original orbit. The next evaluation and the response
of the lower register can overlap.
-/
namespace Rule30.Transit.Junction
open Ruler Panel
open HeadContact (Train)
namespace Site
variable {e : Train} {i : Nat} (s : Site e i) (f : Test) (n : Nat)

theorem load_after : day e i n+e.duration i<s.loadAt f n := by
  have l := s.v.high.2.2.2
  rw [s.address,s.edge,Train.ray] at l
  have t : 3≤(s.v.up.dates (upper s.v f n) n).load :=
    delay _ s.v.up.driven.1
  rw [loadAt,fetch,Port.load,s.v.high.2.2.1,s.pace,day,Train.duration]
  omega

theorem issued_before :
    day e i n<s.loadAt f n ∧ s.loadAt f n<s.releaseAt f n ∧
      s.releaseAt f n<launch e i n ∧ launch e i n<contact e i n := by
  have t := (s.v.up.order (upper s.v f n) n).2.1
  have u := (s.write_window (upper s.v f n) n).2
  have b := (e.timely i).1
  have w := s.load_after f n
  exact ⟨by omega,Nat.add_lt_add_left t _,u,by unfold contact;omega⟩

theorem interval :
    contact e i n<s.handleAt n ∧ s.handleAt n<s.answerAt n ∧
    s.answerAt n<launch e i (n+1) ∧ contact e i n<s.loadAt f (n+1) := by
  have u := s.read_window (lower s.v) n
  have first : contact e i n<s.handleAt n := by
    have le : contact e i n≤s.handleAt n := u.1
    have ne : contact e i n≠s.handleAt n := by
      intro eq
      have q : frame e.seed (s.handleAt n) (e.ray i)=
          frame e.seed (s.releaseAt f n) (e.ray i) := (s.receives f n).1
      rw [← eq,(s.decision f n).2.2.2.2] at q
      exact (show ∀ a : Bool, (!a)≠a by decide) _ q
    omega
  exact ⟨first,u.2.1,u.2.2,s.load_after f (n+1)⟩

end Site
end Rule30.Transit.Junction
