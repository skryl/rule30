import Rule30.CompassTallyEncoding

/-!
A single orbit has a countdown at *each* digit of B. At level j
the counter is the high quotient C of B, at the launches for which
the j low bits are all one. These levels are nested, not separate
free programs. No depth bound is supplied in the initial patch.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Tally
open HeadContact (Train)
open Ruler (frame add)

def point (j c : Nat) := 2^j*(c+1)-1

theorem indexed (j c : Nat) : point j c+1=2^j*(c+1) := by
  have := Nat.mul_pos (Nat.two_pow_pos j) (Nat.succ_pos c)
  exact Nat.sub_add_cancel this

theorem quotient (j c : Nat) : point j c/2^j=c := by
  have h := indexed j c
  have p := Nat.two_pow_pos j
  rw [Nat.mul_succ] at h
  rw [show point j c=2^j*c+(2^j-1) by omega,Nat.mul_add_div p,
    Nat.div_eq_of_lt (by omega),Nat.add_zero]

theorem increment (j c : Nat) : point j (c+1)=point j c+2^j := by
  have h := indexed j (c+1)
  rw [Nat.mul_succ _ (c+1),← indexed] at h
  omega

theorem due (j c : Nat) : 2^j ∣ point j c+1 := ⟨_,indexed j c⟩

namespace Board
variable (q : Board)

def deeper (j : Nat) : Board where
  e := q.e
  i := q.i+j
  room := by
    by_cases u : j=0
    · rw [u,Nat.add_zero];exact q.room
    exact Nat.le_trans q.room (Nat.le_of_lt (q.e.increasing (by omega)))

def level (j a c : Nat) := frame (q.epoch (point j c)) ((q.deeper j).age a)

def levelCost (j a c : Nat) := if a=0 then 1+q.rest (point j c) j else 1

theorem height (j : Nat) :
    q.cap+q.delay j=(q.deeper j).cap+1 ∧ j≤2*(q.deeper j).cap+4 := by
  have h := (q.times 0 j).2.1
  have k := (q.e.bounds (q.i+j)).1
  have u : 5≤q.e.distance (q.i+j) := (q.deeper j).room
  change q.cap+q.delay j=(q.e.distance (q.i+j)-3)/2+1 ∧
    j≤2*((q.e.distance (q.i+j)-3)/2)+4
  unfold Train.duration L at h
  omega

theorem entry (j c : Nat) :
    q.level j (q.deeper j).cap c=q.row q.cap (point j c) := by
  rw [level,row,age,age,L,L,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]

theorem countdown {j a : Nat} (h : a≤(q.deeper j).cap) (c : Nat) {u : Nat} (hu : u≤a) :
    frame (q.level j a c) u=q.level j (a-u) c := by
  rw [level,level,←add,show (q.deeper j).age a+u=(q.deeper j).age (a-u)
    by unfold age L;omega]

theorem alignment {j a : Nat} (h : a≤(q.deeper j).cap) (c : Nat) :
    frame (q.row q.cap (point j c)) ((q.deeper j).cap-a)=q.level j a c := by
  rw [←q.entry,q.countdown (Nat.le_refl _) _ (by omega),
    show (q.deeper j).cap-((q.deeper j).cap-a)=a by omega]

theorem finalWrite (j c : Nat) :
    frame (q.level j 0 c) 1=q.hit q.cap (point j c) j := by
  rw [←q.alignment (Nat.zero_le _) _,←add,hit,(q.height j).1,Nat.sub_zero]

theorem levelReset (j c : Nat) :
    frame (q.level j 0 c) (q.levelCost j 0 c)=q.level j (q.deeper j).cap (c+1) := by
  rw [levelCost,if_pos rfl,add,q.finalWrite,q.later (Nat.le_refl _) (due j c),
    q.entry,increment]

theorem levelStep {j a : Nat} (h : a≤(q.deeper j).cap) (c : Nat) :
    frame (q.level j a c) (q.levelCost j a c)=
      q.level j ((q.deeper j).nextA a) (nextB a c) := by
  by_cases z : a=0
  · rw [z,nextA,nextB,if_pos rfl,if_pos rfl]
    exact q.levelReset j c
  rw [levelCost,nextA,nextB,if_neg z,if_neg z,if_neg z]
  exact q.countdown h _ (by omega)

/-- The same tap carries the old parity throughout the countdown.
All higher rays are identical to a standalone countdown board. -/
theorem agrees (j a c : Nat) (k : Int) (h : q.tap j≤k) :
    q.level j a c k=(q.deeper j).row a c k := by
  rw [level,row]
  apply Ruler.same (a:=q.tap j) _ _ _ h
  intro i hi
  have v : q.epoch (point j c)=
      q.e.phase (2^(q.i+j)*((c+1)*(2*(point j c+1)+1))) := by
    rw [epoch,rank,stamp,Nat.pow_add,Nat.mul_assoc,←Nat.mul_assoc (2^j),←indexed]
  rw [v]
  change _=q.e.phase (2^(q.i+j)*rank c) i
  by_cases t : i=q.tap j
  · rw [t,tap,q.e.value,q.e.value,rank,stamp,odd_mul,odd_mul]
  have u : q.e.ray (q.i+j)<i := by change q.tap j<i;omega
  exact (q.e.armed _ _ i u).trans (q.e.armed _ _ i u).symm

theorem signal {j a : Nat} (h : a≤(q.deeper j).cap) (c : Nat) :
    let x := q.level j a c
    let r := q.tap j
    x (r+2)=flag a ∧ x r=parity c ∧ frame x 1 r=(x r ^^ x (r+2)) := by
  have g := q.agrees j a c
  have m := Ruler.same g 1 _ (Int.le_refl _)
  dsimp only
  rw [m,g _ (by omega),g _ (Int.le_refl _)]
  exact ⟨((q.deeper j).wires h c).1,(q.deeper j).literal h c,(q.deeper j).write h c⟩

theorem returns {j a : Nat} (h : a≤(q.deeper j).cap) (c : Nat) :
    let x := q.level j a c
    let y := frame x (q.levelCost j a c)
    let r := q.tap j
    0<q.levelCost j a c ∧ y r=frame x 1 r ∧
      y (r+2)=flag ((q.deeper j).nextA a) ∧
      frame y 1 r=(frame x 1 r ^^ y (r+2)) := by
  have u := q.signal h c
  have v := q.signal ((q.deeper j).bound h) (nextB a c)
  dsimp only
  rw [q.levelStep h,v.2.2,v.2.1,u.2.2,u.1,u.2.1,(bump ..).2]
  exact ⟨by unfold levelCost;split <;> omega,rfl,v.1,rfl⟩

end Board
end Rule30.Rotor.Front.Pair.Compass.Tally
