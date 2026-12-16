import Rule30.CopperSkeinTail

/-! The two-point detector runs continuously across the intervention. Neither the detector nor the program restarts. -/
namespace Rule30.Copper.Skein
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → switchBit
set_option Elab.async false

def altered (x : Row) (t : Nat) (i : Int) (s : Nat) :=
  if s<t then run x s else run (switchBit (run x t) i) (s-t)

def pulse (r : Nat → Row) (s : Nat) :=
  12≤s ∧ r (s-12) 2=false ∧ r s 2=false
def report (r : Nat → Row) := ∃s,pulse r s
def first (r : Nat → Row) (d : Nat) := pulse r d ∧ ∀s<d,¬pulse r s

variable {x : Row} {t d : Nat} {i : Int}

theorem still (l : 14≤i) (s : Nat) (g : s<t+12) :
    altered x t i s 2=run x s 2 := by
  rw [altered]
  split
  · rfl
  conv => rhs;rw [←Nat.add_sub_of_le (by omega : t≤s),run_add]
  apply light_cone
  intro j _ h
  rw [switchBit,if_neg (by omega)]

theorem stable (l : 14≤i) (s : Nat) (g : s<t+12) :
    pulse (altered x t i) s ↔ Weft.pulse x s := by
  rw [pulse,Weft.pulse,still l _ g,still l (s-12) (by omega)]

theorem shifted (x : Row) (t : Nat) (i : Int) (s : Nat) (g : t+12≤s) :
    pulse (altered x t i) s ↔ Weft.pulse (switchBit (run x t) i) (s-t) := by
  rw [pulse,Weft.pulse,altered,altered,if_neg (by omega),if_neg (by omega),
    show s-12-t=s-t-12 by omega]
  exact and_congr (by omega) Iff.rfl

theorem stitch {r : Prop} (l : 14≤i) (g : t≤d)
    (p : ∀s<t+12,¬Weft.pulse x s)
    (f : (r → Weft.onset (switchBit (run x t) i) (d-t+15)) ∧
      (¬r → ¬Weft.detects (switchBit (run x t) i))) :
    (r → first (altered x t i) (d+15)) ∧
    (¬r → ¬report (altered x t i)) := by
  have pre (s : Nat) (a : s<t+12) := mt (stable (x:=x) l s a).mp (p _ a)
  constructor
  · intro a
    constructor
    · rw [shifted _ _ _ _ (by omega),show d+15-t=d-t+15 by omega]
      exact (f.1 a).1
    intro s h
    by_cases q : s<t+12
    · exact pre _ q
    rw [shifted _ _ _ _ (by omega)]
    exact (f.1 a).2 _ (by omega)
  rintro a ⟨s,h⟩
  by_cases q : s<t+12
  · exact pre _ q h
  exact f.2 a ⟨_,(shifted _ _ _ _ (by omega)).mp h⟩

theorem retarget (u v : Tape) (a : Bool) (h : u.foldl act .first=pin a) :
    let w := u++Op.swap::v
    let y := altered (row w .first) (78*u.length) (tip w.length (v.length+1))
    let b := (Op.swap::v).foldl act (pin (!a))
    (b=.first → first y (duration w.length+15)) ∧
    (b≠.first → ¬report y) := by
  dsimp only
  apply stitch (t:=78*u.length)
  · unfold tip coast atSite site;rw [List.length_append,List.length_cons];omega
  · unfold duration;rw [List.length_append];omega
  · intro s g
    have p := packet (base (u++Op.swap::v)) .first
    exact Weft.absent (before p) (ready p) s (fun _ => by
      unfold duration;rw [List.length_append];omega)
  exact tail u v a h

end Rule30.Copper.Skein
