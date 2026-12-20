import Rule30.TrackSpoolSpindleDuetCause

/-!
A reusable two-letter clock. In 18 ticks, the first byte passes
through and controls the second byte. If the first is high the
second toggles, otherwise it clears. Every intermediate arrival
is another pair of literal X letters.
-/
namespace Rule30.TrackSpool.Spindle.Duet
open HiddenTile (Strip)
open StripPlan (Part)
open Ruler (frame)
set_option maxHeartbeats 14000000
set_option Elab.async false

def clock : Part := ⟨30,18,0x17317bf,by decide,by decide⟩
def step (a b : Bool) := a && !b
def pulse (a b : Bool) : Nat → Bool
  | 0 => b
  | n+1 => step a (pulse a b n)
def date (n : Nat) := 18*n
def port (j : Int) (n : Nat) := j-30*↑n

theorem checkClock : ∀a b : Bool,∀u : Fin 64,
    (Quotient.Delay.Select.advance (2^30*(2^16*u.val+pair a b)+clock.code) 18)%65536=
      pair a (step a b) := by
  decide +kernel

theorem down (b : Bool) (n : Nat) : pulse false b (n+1)=false := rfl

theorem up (b : Bool) (n : Nat) :
    pulse true b (2*n)=b ∧ pulse true b (2*n+1)=(!b) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ]
    change step true (pulse true b (2*n+1))=b ∧ step true (step true (pulse true b (2*n+1)))=(!b)
    rw [ih.2]
    cases b <;> exact ⟨rfl,rfl⟩

variable {x : Row} {j : Int} {a b : Bool} {ps : List Part} {n : Nat}

theorem Two.clear (h : Two x j a b) : StripPlan.Clear x j clock := by
  intro i l
  change i+30<2*18 at l
  rw [h _ (by omega)]
  exact (check a b).2.2.1 ⟨_,by omega⟩

theorem Two.tock (h : Two x j a b) (s : Strip x (j-30) 30 clock.code) :
    Two (frame x 18) (j-30) a (step a b) := by
  obtain ⟨u,v⟩ := Burst.room h (check a b).1 6
  have g := HiddenTile.Pace.join (l:=30) s v clock.bound
  exact (Quotient.Delay.Select.steps g 18).trim (Nat.le_refl _) (checkClock a b u)

theorem Two.ticks (h : Two x j a b)
    (s : StripPlan.Ready x j (List.replicate n clock++ps)) :
    Two (frame x (date n)) (port j n) a (pulse a b n) ∧
    StripPlan.Ready (frame x (date n)) (port j n) ps := by
  induction n generalizing ps with
  | zero =>
    rw [List.replicate_zero,List.nil_append] at s
    simpa [date,port,Ruler.origin,pulse] using And.intro h s
  | succ n ih =>
    rw [List.replicate_succ',List.append_assoc,List.singleton_append] at s
    obtain ⟨q,t⟩ := ih s
    rw [date,Nat.mul_succ,←date,Ruler.add,show port j (n+1)=port j n-30 by unfold port;omega]
    exact ⟨q.tock t.first,t.again q.clear⟩

end Rule30.TrackSpool.Spindle.Duet
