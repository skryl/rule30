import Rule30.WatchHeadSieveSwitch

/-! No restriction on the number of previous rounds. The terminal
condition is checked on the evolved word, never read from a schedule. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve

def landing (z n : Nat) := expose (iterateSource advance z n)

theorem pass {z n d : Nat} (a : allowed z) (h : prior z n) (p : armed (landing z n) d=true) :
    if (landing z n).testBit 32 then ¬guarded.eventually (station z)
    else Report (station z) (20*n+4+d) := by
  obtain ⟨e,k⟩ := exposed a h
  have v := outcomeAt p
  cases g : (landing z n).testBit 32
  · rw [g,if_neg (by decide)] at v
    refine ⟨by rw [run_add,e];exact v.1,?_⟩
    intro t l
    by_cases w : t<20*n+4
    · exact k _ w
    rw [show t=20*n+4+(t-(20*n+4)) by omega,run_add,e]
    exact v.2 _ (by omega)
  rw [g,if_pos rfl] at v
  rintro ⟨t,f⟩
  by_cases w : t<20*n+4
  · exact k _ w f
  rw [show t=20*n+4+(t-(20*n+4)) by omega,run_add,e] at f
  exact v ⟨_,f⟩

theorem delivery {z n d : Nat} (a : allowed z) (h : prior z n) (p : armed (landing z n) d=true) :
    guarded.eventually (station z) ↔ run (station z) (20*n+4) 33=false := by
  rw [(exposed a h).1,show panel (expose (iterateSource advance z n)) 33=
    (landing z n).testBit 32 from Watched.Control.right _ _ 32]
  have v := pass a h p
  cases g : (landing z n).testBit 32
  · rw [g,if_neg (by decide)] at v
    exact ⟨fun _ => rfl,fun _ => ⟨_,v.1⟩⟩
  rw [g,if_pos rfl] at v
  exact ⟨fun g => False.elim (v g),fun g => False.elim (Bool.false_ne_true g.symm)⟩

def inspect (ok : Nat → Bool) : Nat → Nat → Bool
  | 0, z => ok z
  | n+1, z => continues z && inspect ok n (advance z)

theorem inspected {z n : Nat} {ok : Nat → Bool} (p : inspect ok n z=true) :
    prior z n ∧ ok (iterateSource advance z n)=true := by
  induction n generalizing z with
  | zero => exact ⟨fun _ h => by omega,p⟩
  | succ n ih =>
    rw [inspect,Bool.and_eq_true] at p
    obtain ⟨a,b⟩ := ih p.2
    refine ⟨?_,b⟩
    intro j l
    cases j
    · exact p.1
    exact a _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
