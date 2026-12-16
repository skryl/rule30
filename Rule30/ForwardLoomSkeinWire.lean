import Rule30.ForwardLoomSkein

/-! One fixed word of 23 instructions. Three indexed visits and the
return all expose the same digit at site 7. Only the all-zero
phase can cause an observation. -/
namespace Rule30.ForwardLoom.Skein
open HiddenTile.Holly (Phase data cost)
open HiddenTile.Holly.Home.Nine

def order := [0,4,4,0,0,3,0, 2,1,0, 1,3,0,0,0, 0,5,3,0,3,4,1,0]
def loop : Feed := fun k => opcode (order[k%23]!)
def slot (p : Nat) (i : Phase) := exec (order.take p) i
def stride := 282601
def Ready (x : Row) (i : Phase) := Aligned x loop 0 i
def board (i : Phase) := place (supply loop 0) i

theorem starts (i : Phase) : Ready (board i) i := initial _ _ _
theorem cycle : Repeats loop 0 23 := by
  refine ⟨by decide,fun k _ => ?_⟩
  rw [loop,loop,Nat.add_mod_right]

theorem common : ∃e : Encoding,∀i : Phase,Ready (e.row (List.replicate i.val false)) i := by
  obtain ⟨a,d,q,_,g⟩ := recurring cycle
  refine ⟨install loop a d q,fun i => ?_⟩
  have z := g (List.replicate i.val false)
  rwa [reads] at z

set_option maxHeartbeats 2000000

theorem full : ∀i : Phase,exec order i=move i := by decide +kernel
theorem free (p : Nat) (l : p<23) (e : p≠16) : cost (loop p).pre<5 :=
  (show ∀j : Fin 23,j.val≠16 → cost (loop j.val).pre<5 by decide +kernel) ⟨p,l⟩ e

theorem only : ∀i : Phase,slot 16 i=4 ↔ i=1 := by decide +kernel

theorem exposed : ∀i : Phase,
    digit (slot 7 i)=digit i ∧ digit (slot 10 i)=digit i ∧ digit (slot 15 i)=digit i :=
  by decide +kernel

theorem ports : slot 7 6=0 ∧ slot 7 3=3 ∧ slot 10 8=0 ∧ slot 10 2=3 ∧
    slot 15 0=0 ∧ slot 15 1=3 := by decide +kernel

theorem front (i : Phase) (p : Nat) (l : p≤23) :
    state loop 0 i p=slot p i := by
  have e := Program.process loop (order.take p) 0 i (by
    intro k h
    rw [List.length_take,show order.length=23 by rfl,Nat.min_eq_left l] at h
    rw [loop,Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
    simp [h])
  rw [List.length_take,show order.length=23 by rfl,Nat.min_eq_left l] at e
  exact e

theorem round (i : Phase) : state loop 0 i 23=move i := by
  rw [front _ _ (by decide)]
  exact full i

theorem back (i : Phase) (n : Nat) : state loop 0 i (23*n)=walk i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := Program.process loop order (23*n) (walk i n) (by
      intro k l
      change k<23 at l
      rw [loop,show (23*n+k)%23=k by omega])
    rw [Nat.mul_succ,Program.combine,Nat.zero_add,ih,walk,←full]
    exact e

theorem inside (i : Phase) (n j : Nat) (l : j<23) :
    state loop 0 i (23*n+j)=slot j (walk i n) := by
  have e := Program.process loop (order.take j) (23*n) (walk i n) (by
    intro k h
    rw [List.length_take,show order.length=23 by rfl,Nat.min_eq_left (by omega)] at h
    rw [loop,show (23*n+k)%23=k by omega]
    simp [h])
  rw [List.length_take,show order.length=23 by rfl,Nat.min_eq_left (by omega)] at e
  rw [Program.combine,Nat.zero_add,back]
  exact e

theorem activeAt (i : Phase) (k : Nat) :
    active (loop k) (state loop 0 i k) ↔ i=1 ∧ k%23=16 := by
  have h : loop k=loop (k%23) := by rw [loop,loop,Nat.mod_mod]
  rw [h]
  by_cases e : k%23=16
  · have p : k=23*(k/23)+16 := by omega
    rw [e,show loop 16=opcode 5 by rfl,mark,show state loop 0 i k=
        slot 16 (walk i (k/23)) from by
          conv => lhs;rw [p]
          exact inside i (k/23) 16 (by decide),only,zeroWalk]
    simp
  exact iff_of_false (fun a => by have := a.1;have := free _ (by omega) e;omega) (fun a => e a.2)

end Rule30.ForwardLoom.Skein
