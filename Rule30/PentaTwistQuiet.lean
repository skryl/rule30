import Rule30.PentaTwistSocket

/-! On rejection the lower stripe sees the same boundary as an
idle Lever. Transfer the negative result to every admissible sender. -/
namespace Rule30.HiddenTile.Balance.Socket
open Pace Pace.Piece
open Ruler (frame)
set_option Elab.async false
variable {x : Row} {a : Bool} {k t : Nat} {w : List Bool}

theorem Sends.floor (h : Sends x a) (g : a=false ∨ k≤w.count true)
    (ht : t<time k w.length) (i : Int) (hi : port k w.length≤i)
    (b : i<port k w.length+158) :
    frame (panel x k w) t i=frame (Lever.panel true k w) t i := by
  rw [east _ _ _ _ _ hi,Lever.east _ _ _ _ _ hi]
  obtain ⟨j,p,r,c,e,_,f⟩ := h.slice g ht
  have m := c.endOf.phase_eq f
  rw [e] at m
  have z := Lever.buffer (a:=true) (Or.inl rfl) ht
  have w1 : width tail=234 := by decide
  have b1 : i=port k w.length+158-↑(width tail)+↑(i-port k w.length+76).toNat := by omega
  have b2 : (i-port k w.length+76).toNat<width tail := by omega
  have both {y : Row} (u : Cold y (port k w.length+158) t tail) :
      y i=(image t tail).testBit (i-port k w.length+76).toNat := by
    have v := strip (r:=[]) (bs:=tail) (by rwa [List.append_nil] :
      Cold y (port k w.length+158) t (tail++[]))
    conv => lhs;rw [b1]
    exact v _ b2
  exact (both m).trans (both z).symm

theorem Sends.below (h : Sends x a) (g : a=false ∨ k≤w.count true)
    (ht : t≤time k w.length) (i : Int) (hi : i<port k w.length) :
    frame (panel x k w) t i=frame (Lever.panel true k w) t i := by
  induction t generalizing i with
  | zero =>
    rw [Ruler.origin,Ruler.origin,panel,if_pos (by unfold launch;omega),
      Lever.panel,if_pos hi]
  | succ t ih =>
    have all (z : Int) (b : z≤i+2) :
        frame (panel x k w) t z=frame (Lever.panel true k w) t z := by
      by_cases u : z<port k w.length
      · exact ih (by omega) _ u
      exact h.floor g (by omega) z (by omega) (by omega)
    rw [advance,advance,all i (by omega),all (i+1) (by omega),all (i+2) (by omega)]

theorem Sends.silent (h : Sends x a) (g : a=false ∨ k≤w.count true) (t : Nat) :
    ¬detector.fires (run (panel x k w) t) := by
  by_cases d : t<time k w.length
  · rw [fires]
    intro hit
    by_cases l : t+12≤time k w.length
    · obtain ⟨j,p,r,c,e,f,_⟩ := h.slice g d
      apply c.clear (-12-↑t) (by
        rw [width_append,show width tail=234 by decide]
        unfold port at e;omega) (by omega)
      intro i hi
      rw [←east x k w t _ (by unfold port;omega)]
      exact hit i hi
    apply Lever.silent (a:=true) (k:=k) (w:=w) (Or.inl rfl) t
    rw [fires]
    intro i hi
    rw [←hit i hi]
    symm
    by_cases j : -12-↑t+↑i<port k w.length
    · exact h.below g (by omega) _ j
    exact h.floor g d _ (by omega) (by unfold port;omega)
  have p (u : Nat) (i : Int) (hi : i≤ -7) :
      run (panel x k w) (time k w.length+u) i=decide (i%2=1) := by
    induction u generalizing i with
    | zero =>
      have z := h.below g (Nat.le_refl _) (i-↑(time k w.length)) (by unfold port;omega)
      rw [frame,frame,Int.sub_add_cancel] at z
      rw [Nat.add_zero,z]
      exact Lever.stripe (a:=true) (Or.inl rfl) 0 i hi
    | succ u ih =>
      rw [←Nat.add_assoc,run,step,localRule,ih (i-1) (by omega),ih i hi]
      by_cases e : i%2=1
      · rw [decide_eq_true e,decide_eq_false (show (i-1)%2≠1 by omega),Bool.true_or]
        rfl
      rw [ih (i+1) (by omega),decide_eq_false e,decide_eq_true (show (i-1)%2=1 by omega),
        decide_eq_true (show (i+1)%2=1 by omega)]
      rfl
  rw [fires]
  intro bad
  have f := bad 5 (by decide)
  have s := p (t-time k w.length) (-7) (by decide)
  rw [show time k w.length+(t-time k w.length)=t by omega] at s
  rw [frame,show (-12:Int)-↑t+↑(5:Nat)+↑t= -7 by omega,s] at f
  exact Bool.false_ne_true f.symm

end Rule30.HiddenTile.Balance.Socket
