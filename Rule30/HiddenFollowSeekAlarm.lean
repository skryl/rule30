import Rule30.HiddenFollowSeekLoad

/-!
Clear any subset of physical pins at installation. The least selected
one launches the pulse that reaches the fixed detector. The eastern
suffix, including every other selected one, is unrestricted.
-/
namespace Rule30.HiddenFollow.Phase.Seek
open HiddenTile
open Bridge (Arrival)
open Ruler (frame)
open Countdown (Idle Counter time alarm)

def count (k : Nat) := 11+39*k
def Initial (f a : Bits) (k : Nat) := selected f a k ∧ ∀i,i<k → ¬selected f a i

variable {x : Row} {k i : Nat} {f a : Bits} {b : Bool}

private theorem bottom {j : Int} {p : Nat} {v : List Bool}
    (h : Cold x j p v) (n : v≠[]) :
    Border x (j-↑(distance v)) (p+13*v.length) := by
  cases v with
  | nil => contradiction
  | cons c v =>
    rw [Cold] at h
    have g : Cold x (j-↑(span c)) (p+13) (v++[]) := by simpa using h.2
    have s := g.bottom (exposed h.1)
    rw [distance,List.length_cons,
      show j-↑(span c+distance v)=j-↑(span c)-↑(distance v) by omega,
      show p+13*(v.length+1)=p+13+13*v.length by omega]
    exact s

private theorem floor {t : Nat}
    (h : Cold x (home k+31671) (4+t) (program b)) : Border x (home k) (4+t) := by
  obtain ⟨u,l,_⟩ := equal b
  have d := bottom h (fun e => by rw [e,List.length_nil] at l;exact Nat.noConfusion l)
  rw [u,l,show home k+31671-↑(31671:Nat)=home k by omega] at d
  exact d.rephase (by omega)

theorem sleeping (h : ∀k,Stored x (home k) (f k)) (t : Nat) (k : Nat) :
    Cold (frame x t) (home k+31671) (4+t) (program (f k)) := by
  induction t generalizing k with
  | zero => rw [Ruler.origin];exact h k
  | succ t ih =>
    have g := floor (ih (k+1))
    rw [stride] at g
    exact (ih k).advance g

theorem idle (g : ∀k,¬selected f a k) : Idle (load f a) 161 := by
  have h : ∀k,Stored (load f a) (home k) (f k) := fun k => earlier (filled f) (g k)
  exact ⟨Tap.supply (left f a),fun t => floor (sleeping h t 0)⟩

theorem crossing (h : ∀i,i<k → Stored x (home i) (f i))
    {t : Nat} (g : Arrival x (home k) 4 State.base t) :
    Arrival x 161 4 State.base (t+23868*k) := by
  induction k generalizing t with
  | zero => simpa [home] using g
  | succ k ih =>
    rw [stride] at g
    have s := (h k (by omega)).pass g
    have z := ih (fun i l => h i (by omega)) s
    rwa [show t+23868+23868*k=t+23868*(k+1) by omega] at z

theorem active_counter (h : Initial f a k) : Counter (load f a) 161 (count k) := by
  have z := crossing (f:=f) (fun i l => earlier (filled f) (h.2 i l)) (emit (filled f) h.1)
  rw [show 6732+23868*k=612*count k by unfold count;omega] at z
  exact ⟨Tap.supply (left f a),z⟩

theorem silent (h : ∀k,¬selected f a k) (t : Nat) : ¬alarm.fires (run (load f a) t) :=
  (idle h).never t

theorem first (h : Initial f a k) :
    alarm.fires (run (load f a) (time (count k))) ∧
    ∀t<time (count k), ¬alarm.fires (run (load f a) t) := (active_counter h).first

theorem begins (h : selected f a k) : ∃i,Initial f a i := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases v : ∃i,i<k ∧ selected f a i
    · obtain ⟨i,l,u⟩ := v
      exact ih i l u
    exact ⟨k,h,fun i l u => v ⟨i,l,u⟩⟩

theorem intersection (f a : Bits) : alarm.eventually (load f a) ↔ ∃k, selected f a k := by
  constructor
  · rintro ⟨t,h⟩
    exact Classical.byContradiction fun e => silent (fun k u => e ⟨k,u⟩) t h
  rintro ⟨k,h⟩
  obtain ⟨i,v⟩ := begins h
  exact ⟨_,(first v).1⟩

theorem random_access (f : Bits) (k : Nat) :
    alarm.eventually (Relay.put (stock f) (pin (home k)) false) ↔ f k=true := by
  rw [←single,intersection]
  simp [selected,ask]

theorem readout (h : Initial f a k) (n : Nat) :
    run (load f a) (time (count k)+1776*n) (-612*↑n)=true := by
  have s := (active_counter h).continues n
  rwa [show (161:Int)-161-612*↑n= -612*↑n by omega] at s

end Rule30.HiddenFollow.Phase.Seek
