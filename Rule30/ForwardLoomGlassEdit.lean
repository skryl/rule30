import Rule30.ForwardLoomGlassTrace

/-! Disturb either bit of a positive literal pattern. The tap
intervention vetoes every high parse. The phase intervention
keeps the tap high but prevents *any* nonempty parse. -/
namespace Rule30.ForwardLoom.Glass
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision digit)
open Rotor.Front.Pair.Compass.Queue (launch aligned)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Ruler (frame)

def change (x : Row) (p : Int) : Row :=
  fun i => if i=p then !(x i) else x i

theorem rightmost (x : Row) (p : Int) : Rightmost (change x p) x p :=
  ⟨by simp [change],fun _ h => if_neg (by omega)⟩

variable {c : Clock} {i j k n : Nat} {w v : Word} {x : Row} {f : Rule}

theorem short (a : c.parse x k v=true) (l : j≤precision k v)
    (h : ∀r>c.tap j,x r=c.row n r) :
    (c.E+n)%2^j=launch k v%2^j := by
  let z := c.offset (launch k v) (precision k v)
  have b : n%2^j=z%2^j := by
    rw [←c.residue,c.band]
    intro r u e
    rw [←h _ u]
    apply (c.band ..).mp a _ _ e
    rcases Nat.lt_or_eq_of_le l with d|d
    · exact Int.lt_trans (c.decreasing d) u
    exact d ▸ u
  obtain ⟨m,g⟩ := Nat.pow_dvd_pow 2 l
  rw [←Nat.add_mod_mod,b,Nat.add_mod_mod]
  unfold z
  rw [c.offset_age,g,Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem address (e : c.E+n=launch j w) (a : c.parse x k v=true)
    (h : ∀r>c.tap (j+1),x r=c.row n r) : k=j := by
  rcases Nat.lt_trichotomy k j with l|l|l
  · have t := short (n:=n) (j:=k+1) a (by unfold precision;omega)
      (fun r g => h _ (Int.lt_trans (c.decreasing (by omega : k+1<j+1)) g))
    have d : 2^(k+1) ∣ launch j w := Nat.dvd_trans (Nat.pow_dvd_pow _ l) (aligned ..)
    rw [e,digit,Nat.mod_eq_zero_of_dvd d] at t
    exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos _) t.symm)
  · exact l
  have t := short (n:=n) (j:=j+1) a (by unfold precision;omega) h
  have d : 2^(j+1) ∣ launch k v := Nat.dvd_trans (Nat.pow_dvd_pow _ l) (aligned ..)
  rw [e,digit,Nat.mod_eq_zero_of_dvd d] at t
  exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos _) t)

theorem inhibit (h : Local f c i) (e : c.E+n=launch (3*i) (true::w))
    (q : Rightmost x (c.row n) (slot c i-1)) (a : Nat) (b : Bool) (v : Word) :
    c.parse x a (b::v)=false := by
  apply Bool.eq_false_iff.mpr
  intro g
  have d := address e g (fun r l => q.2 r (by unfold slot;omega))
  subst a
  have s := h x b v g
  have t := h.fired e
  rw [read,q.2 _ (by omega)] at s
  rw [read] at t
  have j : c.row n (slot c i)=true := congrArg Prod.fst t
  have u : b=true := (congrArg Prod.fst s).symm.trans j
  rw [u,j,if_pos rfl] at s
  rw [j,if_pos rfl] at t
  exact q.1 ((congrArg Prod.snd s).trans (congrArg Prod.snd t).symm)

theorem veto (h : Local f c i) (e : c.E+n=launch (3*i) (true::w))
    (a : lit (c.row n) (slot c i)) :
    let z := c.row n
    let r := slot c i
    ¬lit (change z r) r ∧ (∀k v,c.parse (change z r) k (true::v)=false) ∧
    ¬lit (change z (r-1)) r ∧ change z (r-1) r=true ∧
      ∀k b v,c.parse (change z (r-1)) k (b::v)=false := by
  refine ⟨?_,Clock.erased e (rightmost ..),?_,?_,inhibit h e (rightmost ..)⟩
  · exact fun g => (rightmost ..).1 (g.1.trans a.1.symm)
  · exact fun g => (rightmost ..).1 (g.2.trans a.2.symm)
  rw [change,if_neg (by omega),a.1]

end Rule30.ForwardLoom.Glass
