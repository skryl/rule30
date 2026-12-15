import Rule30.ForwardLoomStrikeCommon

/-! Exactly when the physical pin is decisive, it says whether
the raw parser sees a mark. The only candidate on the high side
is the first source mark. The fixed detector tests every tick. -/
namespace Rule30.SparseTag.Strike
open Offset (raw chosen)
open ForwardLoom.Balance (Station)
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)

variable (d m n : Nat) (b : Bool)

def pin := run (start d m n b) (station d m n).ticks (station d m n).point

theorem sensitive (h : chosen m n) :
    pin d m n b=true ↔ m+b.toNat≠n+1 := by
  rw [pin,start,Station.contact,contact d m n b h,beq_iff_eq,sensitivity m n b h]

theorem firstMark :
    let i := index d (m+n)
    let w := raw d m n b
    let c := clock d m n b
    let s := station d m n
    c.Mark program.size 3 (c.row s.age) ↔
      Record.stamp w i=s.ticks ∧ Couple.Path target w i ∧ Mark (state program w i) := by
  dsimp only
  have r := reports d m n b
  dsimp only at r
  rw [show (station d m n).age=age d (m+n) from rfl,r]
  constructor
  · intro e
    obtain ⟨t,p,_,z⟩ := timed d m n b ((identity ..).mpr e)
    exact ⟨t,p,z⟩
  rintro ⟨t,p,z⟩
  have g := (trace d m n b).time (index d (m+n))
  rw [t] at g
  have e : age d (m+n)=Focus.Path.elapsed program (raw d m n b) (index d (m+n)) :=
    Nat.eq_of_mul_eq_mul_left (clock d m n b).positive g
  have x := moving d m n b (index d (m+n)) (by
    intro j l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with a|rfl
    · exact (p j a).1
    exact (trace d m n b).steady _ p)
  rw [←r,e]
  exact ((clock d m n b).mark (p:=target) x.1).mp z

theorem trigger (h : chosen m n) (t : Nat) :
    let c := clock d m n b
    let s := station d m n
    let x := start d m n b
    let high := run x s.ticks s.point
    (high=true ↔ c.Mark program.size 3 (c.row s.age)) ∧
    run x (checkpoint d m n) 612=high ∧
    (detector.fires (run x t) ↔ t=report (Offset.size d (m+n)) ∧ high=true) := by
  have z := sensitive d m n b h
  refine ⟨z.trans ((and_iff_right h).symm.trans (reports d m n b).symm),?_⟩
  have a : Margin d m n b (pin d m n b) := by
    rcases h with e|e
    · subst m
      have u : pin d n n b=(!b) := by rw [Bool.eq_iff_iff,z];cases b <;> simp <;> omega
      rw [u];exact falling ..
    subst m
    have u : pin d (n+1) n b=b := by rw [Bool.eq_iff_iff,z];cases b <;> simp <;> omega
    rw [u];exact rising ..
  exact ⟨edge d m n b a,by rw [returnTime d m n b a,(common d m n).2.2.2.2.2];rfl⟩

end Rule30.SparseTag.Strike
