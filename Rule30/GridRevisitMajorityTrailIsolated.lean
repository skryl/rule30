import Rule30.GridRevisitMajorityTrailContract

/-!
Obstruction to a variable queue symbol staying confined to a fixed trit block across arbitrarily many stages. This does not cover a variable symbol that changes an extended nonperiodic suffix or a persistent output difference.
-/
namespace Rule30.Grid.Revisit.Majority.Trail.Window
open Ruler (frame)
set_option maxHeartbeats 3500000
set_option Elab.async false

variable {x y : Row} {j : Int} {a b c d i k p r s t w : Nat}

/-- Two input streams differ only within a symbol of length `l` before
the next repeating suffix. The repeating suffix may have a different
phase on each run. A difference remains at `t`, then vanishes for
`k` further ticks. No synchronization with the input symbol is assumed. -/
structure Transfer (x y : Row) (j : Int) (w a l p t k : Nat) : Prop where
  shared : common x y j w
  earlier : quiet x y j a
  positive : 0<p
  repeatX : periodic x j p (a+l) (t+k)
  repeatY : periodic y j p (a+l) (t+k)
  signal : port x (j-↑w) t≠port y (j-↑w) t
  restored : ∀r,t<r → r≤t+k → port x (j-↑w) r=port y (j-↑w) r

variable {l : Nat}

theorem Transfer.inside (f : Transfer x y j w a l p t k) (m : 2≤w)
    (enough : bound p w≤k) : a+w/2≤t ∧ t<a+l := by
  have eq := f.restored (t+bound p w)
    (by have hp : 0<bound p w:=Nat.mul_pos f.positive (Nat.pow_pos (by decide));omega)
    (by omega)
  exact contract m f.shared f.earlier (fun _ r e=>f.repeatX _ r (by omega))
    (fun _ r e=>f.repeatY _ r (by omega)) f.signal eq

theorem Transfer.short (f : Transfer x y j w a l p t k) (m : 2≤w)
    (enough : bound p w≤k) : w<2*l := by
  have h:=f.inside m enough
  omega

/-- At arbitrary padding depth allow a new pair of rows, code phase,
positions, output time and period. Only symbol length and total
physical width are fixed. -/
def ArbitraryPadding (w l : Nat) : Prop :=
  ∀r : Nat, ∃(x y : Row) (j : Int) (a p t : Nat), Transfer x y j w a l p t (p*r)

theorem noWideCopy (m : 2≤w) (big : 2*l≤w) (f : ArbitraryPadding w l) : False := by
  obtain ⟨x,y,j,a,p,t,e⟩ := f (2^w)
  exact Nat.not_lt_of_ge big (e.short m (Nat.le_refl _))

/-- No fixed-length isolated code symbol followed by a repeatable suffix
can be shifted arbitrarily many times across initially common records,
if each complete transfer leaves a transient symbol under arbitrary
padding. The proof applies directly across the entire width. -/
theorem noQueue (l : Nat)
    (model : ∀n : Nat,∃w : Nat,n≤w ∧ ArbitraryPadding w l) : False := by
  obtain ⟨w,wide,e⟩ := model (2*l+2)
  exact noWideCopy (by omega) (by omega) e

/-- A single exact copy of a distinguishing last trit into a later
position is also impossible if repeating padding starts immediately. -/
theorem noDelayedEnd (f : Transfer x y j w a l p t k) (m : 2≤w)
    (enough : bound p w≤k) (later : a+l≤t) : False :=
  Nat.not_lt_of_ge later (f.inside m enough).2

end Rule30.Grid.Revisit.Majority.Trail.Window
