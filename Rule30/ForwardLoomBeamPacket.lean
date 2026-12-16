import Rule30.ForwardLoomBeamDelay
import Rule30.Front

/-! A compact autonomous example. A width-w initial patch supplies
an arbitrary w-bit temporal word at the writer. A second fixed site
gets it after all w issues, following a blank prelude. -/
namespace Rule30.ForwardLoom.Beam

def invert (x : Row) (a : Int) : Row := fun j => if j=a then !x j else x j
def load (bits : Nat → Bool) (j : Int) : Nat → Row
  | 0 => fun _ => false
  | n+1 =>
    let y := load bits j n
    if run y n j=bits n then y else invert y (j-↑n)

def inlet (w : Nat) : Int := -↑(2^w:Nat)
def packet (bits : Nat → Bool) (w : Nat) := load bits (inlet w) w

variable {x : Row} {bits : Nat → Bool} {w t : Nat} {j : Int}

theorem flip (x : Row) (j : Int) : Rightmost x (invert x j) j := by
  exact ⟨by simp [invert],fun i l => (if_neg (show i≠j by omega)).symm⟩

theorem extent (bits : Nat → Bool) (j : Int) (w : Nat) (k : Int)
    (l : k≤j-↑w ∨ j<k) : load bits j w k=false := by
  induction w with
  | zero => rfl
  | succ n ih =>
    simp only [load]
    split
    · exact ih (by omega)
    rw [invert,if_neg (by omega)]
    exact ih (by omega)

theorem sent (bits : Nat → Bool) (j : Int) (l : t<w) : run (load bits j w) t j=bits t := by
  induction w with
  | zero => omega
  | succ n ih =>
    simp only [load]
    by_cases q : t=n
    · subst t
      split
      · assumption
      rename_i h
      have e := ((flip (load bits j n) (j-↑n)).after n).1
      rw [Int.sub_add_cancel] at e
      exact (show ∀a b c : Bool,a≠c → a≠b → b=c by decide) _ _ _ h e
    split
    · exact ih (by omega)
    exact (((flip (load bits j n) (j-↑n)).after t).2 j (by omega)).symm.trans (ih (by omega))

theorem compact (bits : Nat → Bool) (w : Nat) (j : Int) (u : j≤inlet w-↑w ∨ inlet w<j) :
    packet bits w j=false := extent _ _ _ _ u

theorem writer (bits : Nat → Bool) (h : t<w) :
    run (packet bits w) t (inlet w)=bits t := sent _ _ h

theorem clear (bits : Nat → Bool) (w : Nat) : cap (packet bits w) (inlet w) :=
  fun _ l => compact _ _ _ (Or.inr l)

theorem blank (bits : Nat → Bool) (h : t<2^w) :
    run (packet bits w) t 0=false := (clear bits w).later t _ (by unfold inlet;omega)

theorem receive (bits : Nat → Bool) (h : t<w) : run (packet bits w) (2^w+t) 0=bits t := by
  have e := (ordinary (packet bits w) (inlet w)).overlap (clear bits w) h 1
  rw [Nat.mul_one,Nat.add_comm t,show inlet w+↑(2^w:Nat)=0 by unfold inlet;omega] at e
  exact e.trans (writer _ h)

theorem ordered (bits : Nat → Bool) (h : t<w) :
    run (packet bits w) t (inlet w)=run (packet bits w) (2^w+t) 0 ∧ w<2^w :=
  ⟨(writer bits h).trans (receive bits h).symm,Nat.lt_two_pow_self⟩

end Rule30.ForwardLoom.Beam
