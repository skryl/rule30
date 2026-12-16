import Rule30.CopperDartTrial

/-! All sixteen diagnostic reassignments have the stated response at the
fixed station, including the complete prehistory and permanent silence. -/
namespace Rule30.Copper.Dart
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Duo (active negative)
open Repetition
namespace Socket
variable (s : Socket) (a b u v : Bool)

theorem old (t : Nat) (l : t<s.contact a) (i : Int) (k : i≤1) :
    s.trial a b u v t i=run (s.seed a b) t i := by
  rw [trial,if_pos l]
  by_cases m : t<s.time
  · rw [if_pos m]
  rw [if_neg m]
  have f : 0<east (s.g a) := by unfold east;split <;> decide
  have y : i+↑(t-s.time:Nat)<s.upper a := by
    unfold upper base port;unfold contact at l
    have := s.before a
    unfold contact at this;omega
  have z : run (s.takeoff a b u) (t-s.time) i=run (s.board a b) (t-s.time) i :=
    light_cone (fun j _ e => by rw [takeoff,put,if_neg (by omega)])
  rw [z,←s.installed,←run_add,Nat.add_sub_of_le (by omega)]

theorem past (t : Nat) (l : t<s.contact a) : ¬hit (s.trial a b u v t) 0 := by
  have h := station (s.mounted a b) (s.positive a)
  obtain ⟨_,_,_,z⟩ := earlier h (s.before a)
  rw [Int.sub_self] at z
  rw [hit,s.old _ _ _ _ t l _ (by omega),s.old _ _ _ _ t l _ (by omega)]
  exact z _ l

theorem recent (t : Nat) (l : s.contact a≤t) :
    s.trial a b u v t=run (s.project a b u v) (t-s.contact a) := by
  have i : s.time≤s.contact a := Nat.le_add_right ..
  rw [trial,if_neg (by omega),if_neg (by omega)]

theorem onset (h : active u v) :
    hit (s.trial a b u v (s.alarm a)) 0 ∧
    ∀t<s.alarm a, ¬hit (s.trial a b u v t) 0 := by
  obtain ⟨z,w⟩ := send (s.redirect a b u v) (s.positive a) h
  have f := (deliver z w s.links).1
  rw [Int.sub_self] at f
  have i : s.contact a≤s.alarm a := Nat.le_add_right ..
  refine ⟨?_,?_⟩
  · rw [s.recent _ _ _ _ _ i,alarm,Nat.add_sub_cancel_left]
    exact f.1
  intro t l
  by_cases k : t<s.contact a
  · exact s.past _ _ _ _ _ k
  rw [s.recent _ _ _ _ _ (by omega)]
  exact f.2 _ (by unfold alarm at l;omega)

theorem blocked (t : Nat) : ¬hit (s.trial a b true true t) 0 := by
  by_cases k : t<s.contact a
  · exact s.past _ _ _ _ _ k
  have f := locked (s.redirect a b true true) (s.positive a) s.links (t-s.contact a)
  rw [Int.sub_self] at f
  rw [s.recent _ _ _ _ _ (by omega)]
  exact f

theorem diagnostic :
    (∃ t, hit (s.trial a b u v t) 0) ↔ active u v := by
  by_cases h : active u v
  · exact iff_of_true ⟨_,(s.onset a b u v h).1⟩ h
  obtain ⟨rfl,rfl⟩ := negative h
  exact iff_of_false (fun ⟨t,e⟩ => s.blocked _ _ t e) h

end Socket

end Rule30.Copper.Dart
