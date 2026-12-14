import Rule30.CompassFeedback

/-!
A common translation by 44 sites puts every left tail in exactly
the original phase. The bound comes from reversing the stock for
the duration of the launch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port
open Ruler

def compiled (d : Bool) (q c : Nat) (p : Program) :=
  shift (initialRow d q c p) (-44)

def margin (q n : Nat) : Int := 944+20620*n+24*finish q

variable {d : Bool} {p : Program} {q c n : Nat} {x : Row}

theorem arrive_frame (x : Row) (q : Nat) (j : Int) :
    arrive q x j=frame x (finish q) (j-988) := by
  rw [arrive,shift,frame,anchor,finish]
  congr 1
  omega

theorem Ready.tail (h : Ready c (material p 0) x) (f : Ends p n)
    (j : Int) (lo : j< -20620*n) : x j=stock 0 j := by
  rw [← fixed f c _ lo,seed,if_pos (by omega)]
  have u := h.2 (-1-j).toNat
  rwa [show (-1:Int)-↑(-1-j).toNat=j by omega] at u

theorem left (f : Ends p n) (d : Bool) (q c : Nat)
    (j : Int) (lo : j< -margin q n) : compiled d q c p j=stock 0 j := by
  let k := 9*q+3
  have m : Ready (answer d q k).toNat (material p 0)
      (arrive q (initialRow d q k p)) := entered (Nat.le_refl _)
  unfold margin at lo
  have e : compiled d q c p j=compiled d q k p j :=
    source.fixed d q c k (prepare p) _ (by omega)
  rw [e]
  apply recover_left _ (finish q) (-944-20620*n) _ _ (by omega)
  intro u hu
  rw [compiled,move,shift]
  have a := m.tail f (u+944) (by omega)
  rw [arrive_frame,show u+944-988=u+ -44 by omega] at a
  rw [a,stock,stock]
  apply bit.same
  unfold finish start delay probe
  omega

theorem right (d : Bool) (q c : Nat) (p : Program)
    (j : Int) (lo : gap c+75≤j) : compiled d q c p j=false :=
  source.tail d q c (prepare p) _ (by omega)

theorem sameControl (d : Bool) (q c m : Nat) (p : Program)
    (j : Int) (lt : j<44) : compiled d q c p j=compiled d q m p j :=
  source.fixed d q c m (prepare p) _ (by omega)

theorem locate (d : Bool) (q c : Nat) (p : Program) (t : Nat) (j : Int) :
    run (compiled d q c p) t (j+44)=run (initialRow d q c p) t j := by
  have a := congrFun (move (initialRow d q c p) (-44) t) (j+44-t)
  rw [frame,shift,frame,show j+44-t+t=j+44 by omega,show j+44-t+ -44+t=j by omega] at a
  exact a

end Rule30.Rotor.Front.Pair.Compass.Port
