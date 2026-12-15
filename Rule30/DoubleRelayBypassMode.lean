import Rule30.DoubleRelayRuler

/-!
After an exact division on Y, the program puts the quotient back
in single units and branches directly to a dedicated Y loop.
The previous group count is recovered from the remaining unary
height and the reference length of the same physical tape.
-/
namespace Rule30.Two.RelayBypass
open RelayBits (Stage number gap Prefix)

def mode (d w : Nat) := decide (0<w ∧ number (2*w+1) d=2*w)

theorem initial (d : Nat) : mode d d=false := by
  rw [mode,number,if_pos (by omega),decide_eq_false (by omega)]

theorem child {d w : Nat} (h : Prefix d w) :
    mode d (w/2)=decide (w%2=0) := by
  have b := h.bounds
  rw [mode,h.read (by omega) (by omega)]
  apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];omega

def advance : Stage → Bool → Bool
  | .pair _ _,_ | .collect _ _,_ | .second 0 _,_ => false
  | .back 0 _,_ | .restore 0,_ => true
  | .back (_+1) _,v | .restore (_+1),v | .second (_+1) _,v
  | .beginE _,v | .beginO _,v | .scanE _ _,v | .scanO _ _,v | .done,v => v

theorem transfer {d : Nat} {a : Stage} (p : Stage.Legal d a) (h : 0<a.left) :
    mode d a.next.magnitude=advance a (mode d a.magnitude) := by
  cases a
  case' done => contradiction
  case' pair x y =>
    have q := p.step h
    rcases x with _|(_|x) <;> rcases y with _|(_|y) <;>
      simp [Stage.next,Stage.Legal,Stage.magnitude,advance] at q ⊢ <;>
      first | rw [q,initial] | rw [mode,decide_eq_false (by omega)] |
        rw [show d=1 by change gap _ _=d at p;unfold gap at p;omega,initial]
  case' collect r u =>
    change r+u+2=d at p
    cases r
    · rw [Stage.next,Stage.entry_group _ (by omega),show u+2=d by omega,initial,advance]
    rw [Stage.next,Stage.magnitude,show _+(_+1)+2=d by omega,initial,advance]
  case' second r u =>
    cases r with
    | zero =>
      have m := child p
      change mode d ((2*(0+u)+1)/2)=_ at m
      cases u
      · rw [advance,Stage.next,Stage.magnitude,mode,decide_eq_false (by omega)]
      rw [Stage.next,Stage.entry_group _ (by omega),advance]
      rename_i u
      rw [show (2*(0+(u+1))+1)/2=u+1 by omega] at m
      rw [m,Stage.magnitude,decide_eq_false (by omega)]
    | succ r => rw [Stage.next,Stage.magnitude,Stage.magnitude,advance,show r+1+u=r+u+1 by omega]
  case' restore k =>
    cases k
    · rw [Stage.next,Stage.magnitude,advance];exact child p
    rw [Stage.next,Stage.magnitude,Stage.magnitude,advance]
  case' back r u =>
    cases r
    · rw [Stage.next,Stage.entry_group _ (by omega),advance]
      have m := child p
      rw [Stage.magnitude,show 2*(0+u+2)/2=u+2 by omega,decide_eq_true (by omega)] at m
      exact m
    rw [Stage.next,Stage.magnitude,Stage.magnitude,advance]
    congr 1;omega
  case' scanO r u =>
    rw [Stage.next,Stage.magnitude,Stage.magnitude,advance]
    congr 1
  case' beginO k =>
    simp [Stage.next,Stage.magnitude,advance]
  case' beginE k => cases k <;> simp [Stage.next,Stage.magnitude,advance]
  case' scanE r u =>
    cases r <;> rw [Stage.next,Stage.magnitude,Stage.magnitude,advance] <;> congr 1 <;> omega

end Rule30.Two.RelayBypass
