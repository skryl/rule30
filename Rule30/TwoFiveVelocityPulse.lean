import Rule30.TwoFiveVelocityDuration

/-! Concrete sample sites for data-dependent timing. An arithmetic
borrow supplies an example prefix with unbounded digit width. -/
namespace Rule30.Two.Feedback.Five.Arrival
open Rotor.Front (shift)
open Rotor.Front.Pair.Compass
open Guarded (Tile cells ticks)
open Velocity (out station time width)
open Ruler (frame)

def date (ds : List Tile) (n i : Nat) := ticks ds+472320*n+109+129280*i
def place (ds : List Tile) (n i : Nat) : Int :=
  ticks ds-(cells ds:Int)-69120*n-65+129280*i

variable {x : Row} {n i : Nat} {p u v q : Bool} {ds : List Tile}

theorem size.eq (pos : 0<n) : size n+8=576*n := by
  cases n <;> simp [size] <;> omega

theorem Meter.pulse (a : Meter x ds n p u v q) (pos : 0<n)
    (hi : i≤choose (out x ds 0) n) :
    run x (date ds n i) (place ds n i)=decide (i=choose (out x ds 0) n) := by
  have h := (a.elapsed pos hi).2.1
  rw [←Ruler.add,inlet,←Ruler.add,Rotor.Front.move,station,Guarded.after,
    Rotor.Front.move,←Ruler.add,shift,shift,frame] at h
  have z := size.eq pos
  refine Eq.trans ?_ h
  unfold date place time width
  apply (show ∀ t u i j, t=u → i=j → run x t i=run x u j by
    intro t u i j h k;rw [h,k]) <;> omega

theorem Meter.return (a : Meter x ds n p u v q) (pos : 0<n) :
    let r := choose (out x ds 0) n
    run x (date ds n r) (place ds n r)=true ∧
      ∀ i, i<r → run x (date ds n i) (place ds n i)=false :=
  ⟨(a.pulse pos (Nat.le_refl _)).trans (decide_eq_true rfl),
    fun _ hi => (a.pulse pos (Nat.le_of_lt hi)).trans (decide_eq_false (by omega))⟩

theorem arithmetic (d : Rearm.Command) (pos : 0<n) (p u v q : Bool) :
    let ds := [d.tile]
    let x := patch ds n p u v q
    let b := out x ds 0
    b=(!q && decide (d.a=0)) ∧
      Record (size (choose b n)) (station x ds (size n)) ∧
      (∀ i, i≤choose b n → Trial (frame (inlet (station x ds (size n))) (129280*i))
        p u v (decide (i=choose b n))) ∧
      run x (date ds n (choose b n)) (place ds n (choose b n))=true ∧
      ∀ i, i<choose b n → run x (date ds n i) (place ds n i)=false := by
  have h := metered [d.tile] pos p u v q
  exact ⟨h.source,h.count pos,fun _ le => h.elapsed pos le,h.return pos⟩

end Rule30.Two.Feedback.Five.Arrival
