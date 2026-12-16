import Rule30.MovingLinkTwice
import Rule30.MovingLinkClock

/-! The control supplies different cells during the two repairs.
A diagnostic flip on a copy of the final firing stage cancels it.
The receiver in the actual run compares one fixed cell with itself. -/
namespace Rule30.MovingLink.Course
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Repetition (Failed Broken)

variable {x : Row} {d : Int} {b : Bool}

theorem path (h : Supply x d 269 (input b)) :
    x (d+102)=b ∧ run x 53 (d+91)=b ∧ run x 106 (d+89)=(!b) := by
  have a := h.2 101 (by decide)
  have v := (first h).2.2 49 (by decide)
  have w := (twice h).2.2 6 (by decide)
  rw [show d+1+↑(101:Nat)=d+102 by omega] at a
  rw [show d+41+1+↑(49:Nat)=d+91 by omega] at v
  rw [show d+82+1+↑(6:Nat)=d+89 by omega] at w
  rw [←a,←v,←w]
  cases b <;> decide +kernel

/-- Separate diagnostic row. Ordinary operation never applies this edit. -/
def veto (x : Row) (d : Int) : Row := fun j => if j=d+7 then true else x j

theorem cancelled (h : Supply x d 269 (input true)) :
    Locked (veto (run x 106) (d+82)) (d+82) 11 := by
  have r := (twice h).2
  refine ⟨?_,0x756,by decide,?_⟩
  · intro i
    rw [veto,if_neg (by omega),r.1]
  intro i u
  rw [veto]
  split
  · have eq : i=6 := by omega
    rw [eq]
    decide
  have w : ∀ i : Fin 11, i.val≠6 →
      (0x756:Nat).testBit i.val=(finish true).testBit i.val := by decide +kernel
  rw [←r.2 i (by omega)]
  exact w ⟨i,u⟩ (by dsimp; omega)

theorem broken (h : Supply x d 269 (input true)) (n : Nat) :
    Broken (run x) (d-41*↑n) (430+129*n) := by
  obtain ⟨u,v⟩ := returns h n
  rw [show 430+129*n=429+129*n+1 by omega]
  exact missed (station h.1 n) u v (by omega) (by omega)

theorem preserved (h : Supply x d 269 (input false)) (n : Nat) :
    ¬Failed (run x) (d-41*↑n) := by
  rintro ⟨t,m⟩
  apply m
  have r (k : Nat) : run x k (d-41*↑n) = clock (11+n+k) :=
    ticking (station h.1 n) (fun i _ => quiet h n i)
  rw [r,r,clock,clock,show (11+n+(t+13))%13=(11+n+t)%13 by omega]

theorem receiver (n : Nat) (b : Bool) :
    Failed (run (lay (41*↑n) 11 (input b))) 0 ↔ b=true := by
  cases b
  · have e := preserved (start (41*↑n) false) n
    rw [Int.sub_self] at e
    simp [e]
  have e := broken (start (41*↑n) true) n
  rw [Int.sub_self] at e
  exact ⟨fun _ => rfl,fun _ => e.fails⟩

end Rule30.MovingLink.Course
