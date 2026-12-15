import Rule30.ForwardLoomForgeVeto
import Rule30.ForwardLoomForgeSuffix

/-! The active-high second digit at the write itself matters for
the later report. A separate diagnostic on that site removes every
match up to and including the original report date. -/
namespace Rule30.ForwardLoom.Forge

def Late (w : Word) (i : Nat) :=
  w[i]?=some true ∧ i%2=1 ∧ w.length%2=1

def Earliest (w : Word) (i : Nat) := ∀j,j<i → ¬Target w j

def origin (w : Word) := port (-↑w.length)-58
def change (w : Word) (i : Nat) :=
  set (run (board w) (period*i+9)) (origin w) false

variable {w : Word} {i : Nat}

theorem order (w : Word) {j : Nat} (e : i≤j) : date w i≤date w j := by
  rcases Nat.eq_or_lt_of_le e with a|a
  · rw [a];exact Nat.le_refl _
  unfold date period delay
  split <;> split <;> omega

theorem first (g : Target w i) (q : Earliest w i) :
    alarm.fires (run (board w) (date w i)) ∧
    ∀t,t<date w i → ¬alarm.fires (run (board w) t) := by
  refine ⟨(sound w _).mpr ⟨i,rfl,g⟩,?_⟩
  intro t u e
  obtain ⟨j,rfl,h⟩ := (sound w _).mp e
  exact q j (Nat.lt_of_not_ge fun l => (Nat.not_le.mpr u) (order w l)) h

variable (h : Late w i)
include h

theorem Late.target : Target w i := ⟨h.1,.inr h.2.2⟩

theorem Late.date : Forge.date w i=period*(w.length+i)+67 := by
  simp [Forge.date,delay,late,h.2.1,h.2.2]

theorem Late.lane : line w (↑i- -↑w.length)=6 := by
  rw [qualified h.target]
  simp [slot,h.2.1]

theorem Late.ray (u : Nat) :
    Rightmost (run (change w i) u) (run (board w) (period*i+9+u))
      (origin w+↑u) := by
  have a : run (board w) (period*i+9) (origin w)=true :=
    (send (s:=line w) (k:=i) (p:= -(w.length:Int)) (b:=true) h.lane).2.2.1
  have r : Rightmost (change w i) (run (board w) (period*i+9)) (origin w) := by
    constructor
    · rw [change,set,if_pos rfl,a];decide
    intro j e
    rw [change,set,if_neg (by omega)]
  rw [run_add]
  exact r.after u

theorem Late.direct (q : Earliest w i) (u : Nat) (e : u≤period*w.length+58) :
    ¬alarm.fires (run (change w i) u) := by
  have r := h.ray u
  unfold period at e
  by_cases a : u+10<272*w.length+58
  · have n := (first h.target q).2 (period*i+9+u)
      (by rw [h.date]; unfold period;omega)
    intro g
    apply n
    intro j
    rw [←r.2 _ (by
      have v : j.val<11 := j.isLt
      change origin w+↑u< -10+↑j.val
      unfold origin port;omega)]
    exact g j
  let d := 272*w.length+58-u
  have l : d≤10 := by unfold d;omega
  have t : line w (↑(w.length+i:Nat)-0)=6 := by
    rw [show ↑(w.length+i:Nat)-0=↑i- -↑w.length by omega,h.lane]
  rw [show period*i+9+u=period*(w.length+i)+(67-d) by unfold period d;omega,
    show origin w+↑u= -↑d by unfold origin port d;omega] at r
  exact nearMiss t d l r

end Rule30.ForwardLoom.Forge
