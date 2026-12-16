import Rule30.DoubleRelayBobbinTrackLatchDuoOfferPort
import Rule30.CompassBellCrestRelayMount

/-! Two literal data sites per offer, independently editable. The
same receiving bit at site 17 computes NAND at every reached offer.
Two high operands preserve the next test. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Offer
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (short)
open Center.Reverse renaming word → wrd
set_option Elab.async false
open Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
  (Cell anchor field interval background ordinary)

abbrev Inputs := Nat → Bool × Bool
def go (p : Inputs) (k : Nat) := (p k).1 && (p k).2
def prior (p : Inputs) (k : Nat) := ∀j<k,go p j=true
def index (k : Nat) := 1+26*k
def address (k : Nat) : Int := 21+143*↑k
def line (p : Inputs) : Row := fun j =>
  let k := (j-9).toNat/143
  field (!(p k).1) (p k).2 (j-anchor k)

variable {p : Inputs} {x : Row} {k : Nat}

theorem earlier (p : Inputs) (k : Nat) (h : prior p k) {j : Int} (l : j<address k) :
    line p j=bit (38+j) := by
  let n := (j-9).toNat/143
  change field (!(p n).1) (p n).2 (j-anchor n)=_
  have v : bit (47+(j-anchor n))=bit (38+j) := by
    rw [background,show 47+(j-9)=38+j by omega]
  by_cases e : n<k
  · obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp (h n e)
    rw [a,b,Bool.not_true,ordinary,v]
  have z := (interval n).1
  unfold address at l
  rw [field,if_neg (by omega),if_neg (by omega),v]

theorem cells (p : Inputs) (k : Nat) :
    line p (address k)=(!(p k).1) ∧ line p (address k+1)=(p k).2 := by
  have z := (interval k).1
  unfold line address
  rw [show (21+143*↑k-9 : Int).toNat/143=k by omega,
      show (21+143*↑k+1-9 : Int).toNat/143=k by omega]
  dsimp only
  rw [show 21+143*↑k-anchor k=12 by omega,show 21+143*↑k+1-anchor k=13 by omega]
  exact ⟨rfl,rfl⟩

theorem untouched (p : Inputs) (j : Int)
    (e : ∀k,j≠address k ∧ j≠address k+1) : line p j=bit (38+j) := by
  let n := (j-9).toNat/143
  change field (!(p n).1) (p n).2 (j-anchor n)=_
  have z := (interval n).1
  obtain ⟨a,b⟩ := e n
  unfold address at a b
  rw [field,if_neg (by omega),if_neg (by omega),background]
  exact same (by omega)

theorem prep (p : Inputs) : Prepared (line p) := by
  intro j l
  exact earlier p 0 (fun _ h=>False.elim (by omega)) (by unfold address;omega)

theorem localCell (h : prior p k) :
    Cell (line p) (anchor k) (!(p k).1) (p k).2 := by
  intro j l
  have u := (interval k).1
  by_cases g : j<anchor k
  · rw [earlier p k h (by unfold address;omega),field,if_neg (by omega),
      if_neg (by omega),background]
    exact same (by omega)
  unfold line
  rw [show (j-9).toNat/143=k by omega]

theorem timing (f : Cell x (anchor k) (!(p k).1) (p k).2) :
    Clear x (index k) ∧ (first x (11*index k+29) ↔ go p k=false) := by
  have z (u : Nat) (e : first x u) : 40+286*k≤u ∧
      (u=40+286*k → go p k=false) := by
    obtain ⟨r,h,q⟩ := (f.armed.exact u).mp e
    have a : r≠0 := by rintro rfl; exact h.1 f.armed.2
    have b : r≠1 := by rintro rfl; exact h.1 f.result.1
    unfold flightTime at q
    refine ⟨by omega,fun i=>?_⟩
    rw [show r=2 by omega] at h
    have w := f.result.2.2
    apply Bool.eq_false_iff.mpr
    intro g
    obtain ⟨m,n⟩ := (Bool.and_eq_true ..).mp g
    rw [m,n] at w
    exact h.1 w
  constructor
  · intro u e w
    have := (z u w).1
    unfold index at e
    omega
  rw [show 11*index k+29=40+286*k by unfold index;omega]
  refine ⟨fun e=>(z _ e).2 rfl,fun l=>f.report ?_⟩
  unfold go at l
  cases a : (p k).1 <;> cases b : (p k).2 <;> simp [a,b] at l ⊢

theorem contact (z : Prepared x) (f : Cell x (anchor k) (!(p k).1) (p k).2) :
    Free (run x (11*index k)) ∧ read x (index k)=(!go p k) := by
  obtain ⟨w,h⟩ := timing (p:=p) f
  refine ⟨z.west w,Bool.eq_iff_iff.mpr ?_⟩
  rw [z.sensed w,h]
  cases go p k <;> decide

theorem visit (h : prior p k) :
    Free (run (line p) (11+286*k)) ∧ run (line p) (11+286*k) 17=(!go p k) := by
  rw [show 11+286*k=11*index k by unfold index;omega]
  exact contact (prep p) (localCell h)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Offer
