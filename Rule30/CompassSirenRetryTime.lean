import Rule30.CompassSirenPhysical
import Rule30.CompassSirenGate

namespace Rule30.Rotor.Front.Pair.Compass.Siren.Retry

open Pulse (Word)
open Plan (Target)
open CTS (Program Config initial next)
open Ruler (frame)
open Queue (body launch)

/-- Summing the lengths of genuine commands telescopes, including the
initial queue age. There is no input-dependent launch delay to guess. -/
theorem elapsed {q : Program} {m t j : Nat} {c : Config q}
    (h : c.phase=Queue.phase q j)
    (v : Visit q (Queue.install q j c.tape) m t) :
    frame (Queue.install q j c.tape) t=Queue.install q (j+3*m) (after c m).tape ∧
    (Queue.panel q).P*launch j c.tape+t=
      (Queue.panel q).P*launch (j+3*m) (after c m).tape := by
  induction m generalizing j c t with
  | zero =>
    rw [Visit] at v
    rw [v,Ruler.origin]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Visit] at v
    obtain ⟨a,u,e,b,rfl⟩ := v
    obtain ⟨i,w⟩ := c
    change i=_ at h
    subst i
    cases w with
    | nil =>
      have := ((Queue.last q j ..).mp e).1
      contradiction
    | cons d w =>
      have ea := ((Queue.step q j d w ..).mp e).2
      subst a
      let c : Config q := ⟨Queue.phase q j,d::w⟩
      have g : (next c).phase=Queue.phase q (j+3) := Fin.ext (Queue.rotation ..)
      have f : (next c).tape=w++Queue.production q j d := by
        cases d <;> simp [c,next,Queue.production]
      change Visit _ (frame (Queue.install q j (d::w)) (Queue.ticks _
        (Queue.install q j (d::w)) _)) _ _ at b
      rw [Queue.ticks,(Queue.hardware ..).1] at b
      change Visit _ ((Queue.panel q).after (Queue.install q j (d::w)) _) _ _ at b
      rw [Queue.result,←f] at b
      have r := ih g b
      rw [show j+3*(n+1)=j+3+3*n by omega,Ruler.add,Queue.ticks,(Queue.hardware ..).1]
      constructor
      · change frame ((Queue.panel q).after (Queue.install q j (d::w)) _) u=
          Queue.install q (j+3+3*n) (after (next c) n).tape
        rw [Queue.result,←f]
        exact r.1
      change (Queue.panel q).P*launch j (d::w)+((Queue.panel q).P*_+u)=
        _*launch (j+3+3*n) (after (next c) n).tape
      rw [←Nat.add_assoc,←Nat.mul_add,(Queue.crossed ..).2,←f]
      exact r.2

def scale (p : Target) := (Queue.panel (target p).prog).P

theorem dyadic (p : Target) : ∃ e, scale p=2^e := by
  let d := (Queue.data (target p).prog).length
  refine ⟨1+(d+2-3)+4,?_⟩
  change 2*2^(d+2-3)*2^4=_
  rw [Nat.pow_add,Nat.pow_add 2 1,Nat.pow_one]

theorem age {p : Target} {w : Word} {m t : Nat} (v : At p w m t) :
    frame (input p w) t=Queue.install (target p).prog (3*m) (after (start p w) m).tape ∧
    scale p*launch 0 (encode w)+t=
      scale p*launch (3*m) (after (start p w) m).tape := by
  let q := (target p).prog
  have s : input p w=Queue.install q 0 (encode w) := Queue.encoded _ _
  rw [At,s] at v
  rw [s]
  have h : (start p w).phase=Queue.phase q 0 := by
    apply Fin.ext
    simp [start,initial,Queue.phase,q]
  have g := elapsed h v
  rw [Nat.zero_add] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.Siren.Retry
