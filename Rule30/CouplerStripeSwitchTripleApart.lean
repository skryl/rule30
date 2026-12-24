import Rule30.CouplerStripeSwitchTripleGrowth

/-! Different commands cannot become equal by a change of time
origin and a translation taking one selected mark onto the other. -/
namespace Rule30.WriteChain.Switch.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Tower (Live)
open Quartet.Signal (Prefix)

def Same (r : Int) (x y : Fin 7) :=
  ∀i : Fin 7,bit (template (-2-r)) (x.val+i.val)=bit 12 (y.val+i.val)

instance (r : Int) (x y : Fin 7) : Decidable (Same r x y) := by
  unfold Same
  infer_instance

theorem phases (x y : Fin 7) :
    ¬Same 122 x y ∧ ¬Same 131 x y ∧ ¬Same 191 x y ∧
    ¬Same 9 x y ∧ ¬Same 69 x y ∧ ¬Same 60 x y := by
  decide +revert +kernel

theorem possible (m : Input) :
    port m=197 ∨ port m=319 ∨ port m=328 ∨ port m=388 := by
  unfold port gap
  split
  · decide
  split
  · decide
  split <;> decide

theorem choices (m n : Input) : code m=code n ↔ port m=port n := by
  unfold code port gap
  cases A m <;> cases B m <;> cases C m <;> cases A n <;> cases B n <;> cases C n <;> decide

theorem distinct (m n : Input) (e : port m<port n) (x y : Fin 7) :
    ¬Same (port n-port m) x y := by
  obtain ⟨a,b,c,d,f,g⟩ := phases x y
  have p := possible m
  have q := possible n
  have z : port n-port m=122 ∨ port n-port m=131 ∨ port n-port m=191 ∨
      port n-port m=9 ∨ port n-port m=69 ∨ port n-port m=60 := by omega
  rcases z with z|z|z|z|z|z <;> rw [z] <;> assumption

variable {m n : Input} {i j : Int} {s t d : Nat}

theorem shifted (l : port m≤i) (r : port n≤j) (e : port m<port n)
    (h : Prefix (field m) (field n) s t i j d) : False := by
  have v := (live m).clock.distance (live n).clock l r h
  have w : -2-(port n-port m)≤ -2 := by omega
  have a := west (live m).seed _ w
  have b := west (live n).seed (-2) (by decide)
  rw [show template (-2)=12 by decide] at b
  have z := h.west (-2-(port n-port m)) (by have g := (live m).place;omega)
  rw [show j+(-2-(port n-port m)-i)= -2 by omega] at z
  apply distinct m n e ⟨(s+d)%7,by omega⟩ ⟨(t+d)%7,by omega⟩
  intro u
  have o := (a (s+(d+u.val)) (Nat.zero_le _)).symm.trans
    ((z (d+u.val) (by omega)).trans (b (t+(d+u.val)) (Nat.zero_le _)))
  dsimp only
  rw [bit,bit,show ((s+d)%7+u.val)%7=(s+(d+u.val))%7 by omega,
    show ((t+d)%7+u.val)%7=(t+(d+u.val))%7 by omega]
  exact o

theorem aligned (l : port m≤i) (r : port n≤j)
    (h : Prefix (field m) (field n) s t i j d) : code m=code n := by
  rcases Int.lt_trichotomy (port m) (port n) with z|z|z
  · exact False.elim (shifted l r z h)
  · exact (choices m n).mpr z
  exact False.elim (shifted r l z h.symm)

end Rule30.WriteChain.Switch.Triple
