import Rule30.PentaTollSwiftBootFIFO

/-! Enumerate outgoing contacts directly in physical time. Every
assigned return contact is strictly later, including the last
lamp in a burst, and the output stream is in emission order. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.FIFO
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

def width (trip : Bool) : Nat := if trip then 3 else 1
def when (trip : Bool) (k : Nat) :=
  (if trip && decide (k%3=0) then 349 else if trip && decide (k%3=1) then 352 else 69889)
    + 417222*(k/width trip)
def pulse (trip : Bool) (x : Row) (k : Nat) := run x (when trip k) (-1)
def Attached (trip : Bool) (x : Row) (d n : Nat) :=
  ∀k,k<n → seen x (d+k)=pulse trip x k

theorem size (trip : Bool) : 0<width trip := by cases trip <;> decide

theorem ordered (trip : Bool) (k : Nat) : when trip k < when trip (k+1) := by
  cases trip <;> simp only [when,width,Bool.false_and,Bool.true_and,if_false,if_true,
    decide_eq_true_eq,Bool.false_eq_true,Nat.div_one]
  all_goals repeat' first | split | omega

theorem causality (trip : Bool) (d k : Nat) (l : 0<d) :
    417222*(k/width trip)<when trip k ∧ when trip k<417222*(d+k) := by
  have h := Nat.div_le_self k (width trip)
  unfold when
  repeat' first | split | omega

variable {trip : Bool} {x : Row} {d n : Nat}

theorem taps (e : Armed trip x) (j : Nat) :
    run x (349+417222*j) (-1)=(trip && seen x j) ∧
    run x (352+417222*j) (-1)=(trip && seen x j) ∧
    run x (69889+417222*j) (-1)=seen x j := by
  have h := lamps e (3*j)
  rw [if_pos (by omega),show 3*j/3=j by omega,lights,frame] at h
  simp only [←run_add,List.cons.injEq,and_true] at h
  rw [show 344+length*(3*j)+5=349+417222*j by unfold length;omega,
      show 344+length*(3*j)+8=352+417222*j by unfold length;omega,
      show 344+length*(3*j)+69545=69889+417222*j by unfold length;omega] at h
  exact h

theorem emitted (e : Armed trip x) (k : Nat) :
    pulse trip x k=seen x (k/width trip) := by
  obtain ⟨a,b,c⟩ := taps e (k/width trip)
  rw [pulse,when]
  split
  · rename_i h
    have z := ((Bool.and_eq_true _ _).mp h).1
    subst trip
    rw [Bool.true_and] at a
    exact a
  split
  · rename_i h
    have z := ((Bool.and_eq_true _ _).mp h).1
    subst trip
    rw [Bool.true_and] at b
    exact b
  exact c

theorem criterion (e : Armed trip x) (d n : Nat) :
    Attached trip x d n ↔ ∀k,k<n → seen x (d+k)=seen x (k/width trip) := by
  simp only [Attached,emitted e]

theorem held (e : Armed trip x) (j r : Nat) (l : r<3) :
    run x (344+417222*j+139074*r) 4=seen x j := by
  have h := register e (3*j+r)
  rw [frame,show (3*j+r)/3=j by omega,
    show 344+length*(3*j+r)=344+417222*j+139074*r by unfold length;omega] at h
  exact h

theorem returned (e : Armed trip x) (h : Attached trip x d n) (k : Nat) (l : k<n) :
    let b := pulse trip x k
    run x (417222*(d+k)) 220=b ∧
    (∀r,r<3 → run x (344+417222*(d+k)+139074*r) 4=b) ∧
    run x (69889+417222*(d+k)) (-1)=b := by
  exact ⟨h k l,fun r u => (held e _ r u).trans (h k l),(taps e _).2.2.trans (h k l)⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.FIFO
