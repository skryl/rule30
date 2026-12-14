import Rule30.CompassTritMoving

/-!
A physical command exposes an edge bit and a zero bit. These two
signals specify a complete arithmetic update. The same detector
works on every command of the orbit.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Gray (Words)
open Sweep (label target)
open Ruler (frame)

def command (d : Nat) (v : Words) (bits : Bool × Bool) : Words :=
  if bits.1 then divide d v else
  if bits.2 then ⟨v.x+1,base d-1⟩ else ⟨v.x,v.y-1⟩

theorem arithmetic {n : Nat} (h : valid n) (d : Nat) :
    registers d (step n)=command d (registers d n)
      (decide (target n=0),decide ((registers d n).y=0)) := by
  rw [(counterStep h d).2]
  simp [command,run,advance]

namespace Panel
variable (q : Panel)

theorem operation {n : Nat} (h : valid n) (d : Nat) {bits : Bool × Bool} {t : Nat}
    (u : q.status (q.row n) d t=some bits) :
    t=q.time n ∧ frame (q.row n) t=q.row (step n) ∧
      registers d (step n)=command d (registers d n) bits := by
  rw [q.observed h] at u
  split at u
  · rename_i a
    rw [←Option.some.inj u,a]
    exact ⟨rfl,q.done n,arithmetic h d⟩
  contradiction

theorem cycles {n : Nat} (h : valid n) (limit d count : Nat) :
    ∃ a x, limit<a ∧ limit<x ∧ limit<q.elapsed n a ∧
      ∀ r<count, ∀ i<base d,
        let k := a+(base d*r+i)
        let b := label n k
        let y := frame (q.row n) (q.elapsed n k)
        registers d b=⟨x+r,base d-1-i⟩ ∧
          q.status y d (q.time b)=some (false,decide (i+1=base d)) ∧
          frame y (q.time b)=q.row (label n (k+1)) ∧
          registers d (label n (k+1))=
            if i+1=base d then ⟨x+r+1,base d-1⟩ else ⟨x+r,base d-1-i-1⟩ := by
  obtain ⟨a,x,p,v,w⟩ := repeated h limit d count
  refine ⟨a,x,p,v,Nat.lt_of_lt_of_le p (q.reaches n a).1,?_⟩
  intro r hr i hi
  let k := a+(base d*r+i)
  have u := (forever h k).1
  have e := body (forever h a).1 w hr hi
  dsimp only at e
  rw [←Sweep.plus] at e
  obtain ⟨b,c,f⟩ := e
  have g : q.status (q.row (label n k)) d (q.time (label n k))=some (false,decide (i+1=base d)) := by
    rw [q.observed u,if_pos rfl,decide_eq_false (show ¬target (label n k)=0 from Nat.ne_of_gt b),
      decide_eq_decide.mpr f]
  have z := (q.operation u d g).2.2
  unfold step at z
  dsimp only
  rw [(q.reaches n _).2.2,Sweep.succ]
  refine ⟨c,g,q.done _,?_⟩
  change registers d (Sweep.step (label n k))=_
  rw [z]
  change registers d (label n k)=_ at c
  rw [c]
  simp [command]

end Panel
end Rule30.Rotor.Front.Pair.Compass.Trit
