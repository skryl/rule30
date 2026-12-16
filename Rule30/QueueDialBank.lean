import Rule30.QueueDialBand

/-!
Independent initial bits throughout the complete Boolean cube.
The earliest western high guarantees silence against all choices
at higher pins. Idle pins leave the whole reference row intact.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Corridor
open Tower.Sentry.Canal
open Compass.Pulse (Word)
open Watched.Control.Seven.Edge.Sound.Port.Vertical (three)

def pin (j : Nat) := (533:Int)*↑j+7
def set (x : Row) (f : Nat → Bool) : Row :=
  fun i => if i=pin (i.toNat/533) ∧ f (i.toNat/533)=true then true else x i

variable {x : Row} {R : Nat} (w : Lower x (533*↑R) 0) (f : Nat → Bool)

private theorem atPin (j : Nat) :
    set x f (pin j)=if f j then true else x (pin j) := by
  simp [set,show (pin j).toNat/533=j by unfold pin;omega]

theorem same (h : ∀i,f i=false) : set x f=x := by
  funext i
  simp [set,h]

theorem outside (i : Int) (h : ∀j,i≠pin j ∨ f j=false) :
    set x f i=x i := by
  unfold set
  split
  · rename_i a
    rcases h (i.toNat/533) with q|q
    · exact False.elim (q a.1)
    rw [q] at a
    exact False.elim (Bool.false_ne_true a.2)
  rfl

include w
private theorem strip (j : Nat) (h : j<R) :
    Lower x (533*↑j+41) 12 := by
  have p := links w (13*(R-j)-1)
  rw [show (533:Int)*↑R-41*↑(13*(R-j)-1:Nat)=533*↑j+41 by omega] at p
  exact p.phase (by omega)

theorem bit (j : Nat) (h : j<R) : set x f (pin j)=f j := by
  rw [atPin]
  have z : x (pin j)=false := (low (strip w j h)).1
  cases g : f j <;> simp [z]

theorem baseline : Lower (set x f) 0 0 := by
  have u := links w (13*R)
  rw [show (533:Int)*↑R-41*↑(13*R:Nat)=0 by omega] at u
  intro i
  rw [outside f _ (by intro j;left;unfold pin;omega)]
  exact u.phase (u:=0) (by omega) i

theorem shut (j : Nat) (h : j<R) (g : f j=true) :
    ¬Watched.alarm.eventually (set x f) := by
  let k := Odometer.first f j
  obtain ⟨a,b,c⟩ := Odometer.first_spec f j
  have d : f k=true := by
    cases q : f k
    · have e : k=j := c q
      rw [e,g] at q
      contradiction
    rfl
  have l : k<R := Nat.lt_of_le_of_lt a h
  have q := (low (strip w k l)).2
  have m : ∀i≤(533:Int)*↑k+11,set x f i=Tower.trial x (pin k) true i := by
    intro i u
    by_cases e : i=pin k
    · rw [e,atPin,d,Tower.trial,if_pos rfl,if_pos rfl]
    rw [Tower.trial,if_neg e]
    apply outside
    intro y
    by_cases v : i=pin y
    · right
      exact b y (show y<k by unfold pin at v e;omega)
    exact Or.inl v
  have z : Locked (set x f) (533*↑k) 0 := by
    obtain ⟨o,z,good,y⟩ := q
    refine ⟨?_,z,good,?_⟩
    · intro i
      rw [m _ (by omega)]
      exact o _
    intro i hi
    rw [m _ (by omega)]
    exact y i hi
  rintro ⟨i,r⟩
  have o := z.forever (13*k) i
  rw [show (533:Int)*↑k-41*↑(13*k:Nat)=0 by omega] at o
  exact o ((atZero _).mp r)

theorem vetoed (j : Nat) (h : j<R) (g : f j=true) (s : Nat) :
    ¬three (set x f) s :=
  (Watched.Control.Seven.Edge.Sound.Port.Vertical.quietColumn
    (Watched.Control.Seven.Edge.Sound.quiet (baseline w f) (shut w f j h g)) s).1

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Corridor
