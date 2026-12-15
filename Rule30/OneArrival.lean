import Rule30.OneScale

/-! The charge is deliberately slightly too large. On the correct
opening the first lower one is deep enough to exhaust the residual
charge. No earlier reading can do so. -/
namespace Rule30.One
open Rotor.Front.Pair.Compass
open Queue (body)
open ForwardTandem (opening)
open Plan (Target)
open Pulse (Word)
variable (p : Target)

def startWait (n : Nat) (u : Word) := now p n u+1+spare p n u+1
def due (j t e : Nat) := 32*(j-t)+32*e

theorem cost_time (n : Nat) (u v : Word) :
    now p n (u++v)=now p n u+unit p.prog*(body v*8^size n u) := by
  rw [now,added,Nat.mul_add,Nat.mul_comm (8^(n+u.length))]
  rfl

theorem fits (n : Nat) (u v : Word) (l : 0<body v) :
    startWait p n u≤now p n (u++v) := by
  rw [startWait,cost_time,spare]
  have a := Nat.div_le_self (size n u) (block p)
  have m := large (size n u)
  have g := Nat.le_mul_of_pos_left (8^size n u) l
  have b := Nat.mul_le_mul_right (body v*8^size n u) (min_unit p.prog)
  omega

theorem release (n : Nat) (u v : Word) (l : 0<body v) :
    guess p (body v) (size n u) (spare p n u)-64=
      due (now p n (u++v)) (startWait p n u) (spare p n u) := by
  have m := fits p n u v l
  rw [guess,spare,ready,due]
  unfold startWait spare at *
  rw [cost_time] at m ⊢
  omega

def lamp (i : Nat) := if i%unit p.prog=0 then gap p.prog (i/unit p.prog) else 0

theorem strobe (s : Nat) : lamp p (unit p.prog*s)=gap p.prog s := by
  have a := min_unit p.prog
  rw [lamp,Nat.mul_mod_right,if_pos rfl,Nat.mul_div_cancel_left _ (by omega)]

theorem pulse (n i d : Nat) (w : Word) (h : 0<i) (g : i≤now p n w)
    (l : 32*d≤3*n) : due (now p n w) i d<lamp p i ↔ i=now p n w := by
  have u := min_unit p.prog
  by_cases a : i%unit p.prog=0
  · obtain ⟨t,rfl⟩ := Nat.dvd_of_mod_eq_zero a
    have y : unit p.prog*t=unit p.prog*opening n w ↔ t=opening n w :=
      ⟨Nat.mul_left_cancel (by omega),congrArg (unit p.prog*·)⟩
    rw [strobe,now,due,←Nat.mul_sub,y]
    have z := guard p.prog n t (32*d) w (Nat.pos_of_mul_pos_left h)
      (Nat.le_of_mul_le_mul_left g (by omega)) l
    rw [two,Nat.mul_assoc,←Nat.mul_assoc 16 2] at z
    exact z
  have b : i≠now p n w := by
    rintro rfl
    exact a (Nat.mul_mod_right ..)
  simp [lamp,a,b]

end Rule30.One
