import Rule30.DyadicFork
import Rule30.Odometer

/-!
Every finite switch program has a dyadic tower on the *same* row
with stride exactly 16 ticks. Deep enough inside the common left
stock, no dyadic multiple of 16 is a return. The rightmost
discrepancy gives a computable address for each level.
-/
namespace Rule30.Dyadic
open Diagonal.Packets
open Ground (right)
open Switch (Card stock tile)

def marked (r : Row) (t d : Nat) := right r t (-↑d) ^^ r (-↑d)

def depth (r : Row) (R n : Nat) :=
  Odometer.first (marked r (16*2^n)) (R+2*(16*2^n)+75)

private theorem distinct : ∀ d : Fin 76, d.val≠0 →
    ∃ j : Fin 76, tile.testBit ((j.val+d.val)%76)≠tile.testBit j.val := by
  have check : ∀ d : Fin 76, d.val≠0 →
      ¬∀ j : Fin 76, tile.testBit ((j.val+d.val)%76)=tile.testBit j.val := by
    decide +kernel
  intro d hd
  exact Classical.byContradiction (fun h => check d hd (fun j =>
    Classical.byContradiction (fun e => h ⟨j,e⟩)))

private theorem residue (n : Nat) : (49*(16*2^n))%76≠0 := by
  intro h
  apply Arithmetic.odd_not_dvd (by decide : 1<19) (by decide) n
  exact ⟨2^n/19,by omega⟩

theorem distance (r : Row) (R : Nat) (h : Ground.EqualTo r stock (-↑R)) (n : Nat) :
    ∃ d≤R+2*(16*2^n)+75, marked r (16*2^n) d=true := by
  let t := 16*2^n
  let u := (49*t)%76
  obtain ⟨j,hj⟩ := distinct ⟨u,by unfold u;omega⟩ (residue n)
  change tile.testBit ((j.val+u)%76)≠tile.testBit j.val at hj
  let a := R+2*t
  let d := a+((155-(a:Int)-j.val)%76).toNat
  have lo : a≤d := by unfold d;omega
  refine ⟨d,by change d≤a+75;unfold d;omega,?_⟩
  have w : right r t (-↑d)=right stock t (-↑d) :=
    Spatial.cone (fun _ _ => h _ (by unfold a at lo;omega))
  change (right r t (-↑d) ^^ r (-↑d))=true
  rw [w,h _ (by unfold a at lo;omega),Switch.rotated,stock,stock,
    show ((-↑d+(49:Int)*t+155)%76).toNat=(j.val+u)%76 by unfold d u;omega,
    show ((-↑d+(155:Int))%76).toNat=j.val by unfold d;omega]
  exact (show ∀ a b : Bool, a≠b → (a ^^ b)=true by decide) _ _ hj

theorem first_edge (r : Row) (R : Nat) (h : Ground.EqualTo r stock (-↑R))
    (b : ∀ i>0, r i=false) (n : Nat) :
    Top (right r (16*2^n)) r (-↑(depth r R n)) := by
  let t := 16*2^n
  let j := depth r R n
  obtain ⟨_,prior,last⟩ := Odometer.first_spec (marked r t) (R+2*t+75)
  change Arithmetic.Agree j (marked r t) Odometer.blank at prior
  change marked r t j=false → j=R+2*t+75 at last
  have high : marked r t j=true := by
    cases e : marked r t j with
    | true => rfl
    | false =>
      obtain ⟨k,hk,w⟩ := distance r R h n
      have p := last e
      change k≤R+2*t+75 at hk
      change marked r t k=true at w
      by_cases l : k=j
      · rw [l,e] at w;contradiction
      have low : marked r t k=false := prior _ (by omega)
      rw [low] at w;contradiction
  constructor
  · intro i hi
    by_cases a : 0<i
    · rw [Mini.Contact.quiet b _ _ a,b _ a]
    change -↑j<i at hi
    have l : marked r t (-i).toNat=false := prior _ (by omega)
    rw [marked,show -↑(-i).toNat=i by omega] at l
    simpa using l
  exact (show ∀ a b : Bool, (a ^^ b)=true → a=(!b) by decide) _ _ high

def radius (xs : List Card) := 80+392*xs.length

def machine (xs : List Card) (x : Bool) : Tower where
  seed := Switch.row (Switch.pad xs) x
  stride := 16
  pos := by decide
  loc := fun n => -↑(depth (Switch.row (Switch.pad xs) x) (radius xs) n)
  edge := first_edge _ _ (by
    rw [show -↑(radius xs)=( -80-392*↑xs.length:Int) by unfold radius;omega]
    exact (Switch.support xs x).2) (Switch.blank _ _)

theorem bounds (xs : List Card) (x : Bool) (n : Nat) :
    let d := depth (Switch.row (Switch.pad xs) x) (radius xs) n
    n≤d ∧ d≤155+392*xs.length+32*2^n := by
  have a := (machine xs x).bound n
  simp only [machine] at a
  have b : depth (Switch.row (Switch.pad xs) x) (radius xs) n≤radius xs+2*(16*2^n)+75 :=
    (Odometer.first_spec ..).1
  unfold radius at *
  dsimp only;omega

theorem concurrent (xs : List Card) (x : Bool) (m : Nat) :
    Switch.Effect ((machine xs x).state m) (Switch.ray m) (Switch.pad xs m)
      (Switch.eval (Switch.pad xs) x m) :=
  Switch.execute _ _ _

end Rule30.Dyadic
