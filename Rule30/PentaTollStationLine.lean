import Rule30.PentaTollStationPin

/-! The sole assistance is a positive time dilation from site
−1 back to site −1. There is no selector on this line. A high
read on turn k is sent to turn D(k+N), and to no other turn. -/
namespace Rule30.Penta.Toll.Station
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false

structure Line where
  D : Nat
  N : Nat
  pos : 0<D
  delay : 0<N

namespace Line
variable {l : Line} {m k : Nat}

def due (l : Line) (m : Nat) := m%l.D=0 ∧ l.N≤m/l.D
instance (l : Line) (m : Nat) : Decidable (l.due m) := by unfold due;infer_instance
def sender (l : Line) (m : Nat) := m/l.D-l.N
def arrives (l : Line) (k : Nat) := l.D*(k+l.N)

theorem address (l : Line) (k : Nat) :
    l.due (l.arrives k) ∧ l.sender (l.arrives k)=k := by
  rw [due,sender,arrives,Nat.mul_mod_right,Nat.mul_div_cancel_left _ l.pos]
  omega

theorem supplied (g : l.due m) : l.arrives (l.sender m)=m := by
  rw [arrives,sender,Nat.sub_add_cancel g.2]
  have a := Nat.mod_add_div m l.D
  rw [g.1,Nat.zero_add] at a
  exact a

theorem earlier (g : l.due m) : l.sender m<m := by
  have q := Nat.div_le_self m l.D
  have h := g.2
  have d := l.delay
  unfold sender
  omega

theorem none (l : Line) : ¬l.due 0 := fun g => Nat.not_lt_zero _ (earlier g)

def play (l : Line) (x : Row) (m : Nat) : Row :=
  let base := if m=0 then x else run (l.play x (m-1)) period
  let u := if h : l.due m then run (l.play x (l.sender m)) 8 (-1) else false
  raise base u
termination_by m
decreasing_by
  · omega
  exact earlier h

def base (l : Line) (x : Row) (m : Nat) :=
  if m=0 then x else run (l.play x (m-1)) period

def pulse (l : Line) (x : Row) (m : Nat) :=
  if l.due m then run (l.play x (l.sender m)) 8 (-1) else false

theorem atTurn (l : Line) (x : Row) (m : Nat) :
    l.play x m=raise (l.base x m) (l.pulse x m) := by
  rw [play,base,pulse]
  split <;> rfl

theorem start (l : Line) (x : Row) : l.play x 0=x := by
  rw [atTurn,base,pulse,if_pos rfl,if_neg l.none,off]

theorem next (l : Line) (x : Row) (m : Nat) :
    l.base x (m+1)=run (l.play x m) period := by
  rw [base,if_neg (by omega),Nat.add_sub_cancel]

theorem copied (l : Line) (x : Row) (k : Nat) :
    l.pulse x (l.arrives k)=run (l.play x k) 8 (-1) := by
  rw [pulse,if_pos (l.address k).1,(l.address k).2]

def movie (l : Line) (x : Row) : Film := fun t =>
  run (l.play x (t/period)) (t%period)

def voltage (l : Line) (m : Film) (t : Nat) :=
  if t%period=0 ∧ l.due (t/period) then m (period*l.sender (t/period)+8) (-1) else false

theorem within (l : Line) (x : Row) (k j : Nat) (a : j<period) :
    l.movie x (period*k+j)=run (l.play x k) j := by
  rw [movie,Nat.mul_add_div (by unfold period;decide),Nat.div_eq_of_lt a,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt a]

theorem received (l : Line) (x : Row) (k : Nat) :
    l.voltage (l.movie x) (period*k)=l.pulse x k := by
  rw [voltage,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by unfold period;decide),pulse,
    l.within _ _ _ (by unfold period;decide)]
  simp

end Line
end Rule30.Penta.Toll.Station
