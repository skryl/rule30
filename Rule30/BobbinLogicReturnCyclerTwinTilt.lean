import Rule30.BobbinLogicReturnCyclerTwinCosts

/-! A finite certificate suffices to exclude arbitrary mass at
period three. The accompanying C++ checker searches for these
tables outside Lean. All conclusions here assume their validity. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Cut.Lanes
set_option Elab.async false

structure Certificate (value : Board → Nat) (seen : Board → Board → Prop) : Prop where
  invariant (s : Board) (d : Digit) : value (turn s d)=value s
  lower (s : Board) (x : Digit) : 1+value (follow s [x])≤value s+cost s [x]
  beginAt (s : Board) : seen s s
  close (k s : Board) (x : Digit) : seen k s →
    1+value (follow s [x])=value s+cost s [x] →
      seen k (follow s [x]) ∧ ∀d : Digit,d≠0 → follow s [x]≠turn k d

variable {value : Board → Nat} {seen : Board → Board → Prop}
variable (a : Certificate value seen)

include a

theorem Certificate.price (s : Board) (w : Tape) :
    w.length+value (follow s w)≤value s+cost s w := by
  induction w generalizing s with
  | nil => simp [followEmpty,costEmpty]
  | cons x w ih =>
    have i := a.lower s x
    have j := ih (follow s [x])
    rw [List.length_cons,show x::w=[x]++w from rfl,followJoin,costJoin]
    omega

theorem Certificate.avoid (k s : Board) (w : Tape) (v : seen k s)
    (l : 0<w.length) (h : w.length+value (follow s w)=value s+cost s w) :
    ∀d : Digit,d≠0 → follow s w≠turn k d := by
  induction w generalizing s with
  | nil => exact False.elim (Nat.lt_irrefl 0 l)
  | cons x w ih =>
    have i := a.lower s x
    have j := a.price (follow s [x]) w
    rw [List.length_cons,show x::w=[x]++w from rfl,followJoin,costJoin] at h
    obtain ⟨u,r⟩ := a.close k s x v (by omega)
    rw [show x::w=[x]++w from rfl,followJoin]
    by_cases b : w.length=0
    · rw [List.length_eq_zero_iff.mp b,followEmpty]
      exact r
    · exact ih (follow s [x]) u (by omega) (by omega)

theorem Certificate.excludes {p q r : Digit} {u : Tape}
    (h : Active 5 [p,q,r] u) (e : (send 0 u).write≠0) : False := by
  obtain ⟨k,d,x,b,l,f,c⟩ := boardOf h e
  exact a.avoid k k x (a.beginAt k) l (by rw [f,c,a.invariant,Nat.add_comm]) d b f

theorem Certificate.lowerBound {h : Nat} (g : Charged 5 h) : 4≤h := by
  have j := short g
  obtain ⟨s,u,l,⟨p,t,w,rfl,_,_⟩,a0,b⟩ := g
  cases t with
  | nil => simp at l;omega
  | cons q t =>
    cases t with
    | nil => simp at l;omega
    | cons r t =>
      cases t with
      | nil => exact False.elim (a.excludes a0 b)
      | cons i t => simp only [List.length_cons] at l;omega

theorem Certificate.scanner {h : Nat} {f : Frame} (g : Scanner 5 h f) : 4≤h :=
  a.lowerBound g.charged

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Cut.Lanes
