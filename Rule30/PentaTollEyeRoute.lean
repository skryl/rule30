import Rule30.PentaTollEyeSource

/-! Exact remaining physical delivery condition. Both ends
of the requested return are raw samples of the same unedited
orbit. No statement here assumes the existence of a solution. -/
namespace Rule30.Penta.Toll.Station.Driver
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
variable {Q : Type} (u : Driver Q) {x : Row}

def routed (x : Row) (j : Nat) :=
  run x (period*(u.D*j)-344) 220=
    (u.preload j || (decide (u.c.size≤j) && Eye.lamp x (j-u.c.size)))

def Routes (x : Row) := ∀j,0<j → u.routed x j

theorem accPrefix {w z : Nat → Bool} (j : Nat) (h : ∀i,i<j → w i=z i) :
    u.acc w j=u.acc z j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [acc,acc,ih (fun i a => h i (by omega)),h j (by omega)]

theorem answers (h : u.fits x) (j : Nat)
    (e : ∀i,i<j → u.contacts x i=u.stream i) :
    Eye.lamp x (j-u.c.size)=u.sends (j-u.c.size) ∨ j<u.c.size := by
  by_cases a : j<u.c.size
  · exact Or.inr a
  left
  obtain ⟨i,r,w,l⟩ := u.splitTurn (j-u.c.size)
  have b : i<j := by
    have := Nat.le_mul_of_pos_left i u.pos
    have := u.c.large
    omega
  rw [w,u.eyeLamp h,sends,u.answerAt _ _ _ l,u.answerAt _ _ _ l,e i b,
    u.accPrefix i (fun d g => e d (by omega))]

theorem oneRoute (h : u.fits x) (j : Nat) (l : 0<j)
    (e : ∀i,i<j → u.contacts x i=u.stream i) :
    u.routed x j ↔ u.contacts x j=u.stream j := by
  rw [routed,←u.contactTime j l,u.either j,raised]
  rcases u.answers h j e with g|g
  · rw [g]
  simp [Nat.not_le.mpr g]

theorem through (h : u.fits x) (n : Nat) :
    (∀j,j<n → 0<j → u.routed x j) ↔ ∀j,j<n → u.contacts x j=u.stream j := by
  constructor
  · intro a j l
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases e : j=0
      · rw [e,contacts,if_pos rfl,u.either,low,raised,decide_eq_false
          (show ¬u.c.size≤0 by have := u.c.large;omega)]
        rfl
      exact (u.oneRoute h j (by omega) (fun i b => ih i b (by omega))).mp (a j l (by omega))
  intro a j l p
  exact (u.oneRoute h j p (fun i b => a i (by omega))).mpr (a j l)

theorem criterion (h : u.fits x) : u.Routes x ↔ u.contacts x=u.stream := by
  constructor
  · intro a
    funext j
    exact (u.through h (j+1)).mp (fun k _ => a k) j (by omega)
  intro a j l
  exact (u.oneRoute h j l (fun i _ => congrFun a i)).mpr (congrFun a j)

end Rule30.Penta.Toll.Station.Driver
