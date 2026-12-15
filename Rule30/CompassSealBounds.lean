import Rule30.CompassSealOrder

/-!
A finite observation given any bound enclosing both moving
edges. The bound grows with the initial patch and elapsed time.
No uniformly fixed window for the measurement is claimed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Seal

open Pulse (Word)
open Plan (Target)
open Center (Edge)
open Beam (Front)

def view (B : Nat) (x : Row) :=
  observe x ((Beam.left B x:Int)-B) ((B:Int)-Beam.right B x)

theorem positions {x : Row} {B : Nat} {l r : Int}
    (a : Edge x l) (b : Front x r) (u : -(B:Int)≤l) (v : r≤B) (w : l≤r) :
    (Beam.left B x:Int)-B=l ∧ (B:Int)-Beam.right B x=r := by
  have p : Beam.left B x=(l+B).toNat := by
    apply Tally.found (by omega)
    · rw [show (↑(l+B).toNat:Int)-B=l by omega]
      exact a.1
    intro i hi
    exact a.2 _ (by omega)
  have g : Beam.right B x=((B:Int)-r).toNat := by
    apply Tally.found (by omega)
    · rw [show (B:Int)-↑((B:Int)-r).toNat=r by omega]
      have e : x r≠x (r+143) := b.1
      rw [Beam.trigger,Bool.eq_not_of_ne e]
      simp
    intro i hi
    have e := b.2 ((B:Int)-i) (by omega)
    rw [Beam.copy] at e
    rw [Beam.trigger,e,Bool.xor_self]
  rw [p,g];omega

theorem visible (p : Target) (w : Word) (t B : Nat)
    (a : 64*initial p w+2+t≤B) (b : 6+t≤B) :
    view B (run (Bell.input p w) t)=true ↔ Alarm (run (Bell.input p w) t) := by
  obtain ⟨u,v⟩ := positions (B:=B) (leftAt p w t) (rightAt p w t)
    (by unfold left;omega) (by unfold right;omega) (by unfold left right;omega)
  rw [view,u,v,observe,Bool.and_eq_true,alarm,entry]

theorem finite (p : Target) (w : Word) :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔
      ∃ t, view (64*initial p w+6+t) (run (Bell.input p w) t)=true := by
  rw [detects]
  exact exists_congr fun t => (visible p w t _ (by omega) (by omega)).symm


theorem matchFirst {u v : Arithmetic.Tape} {n : Nat}
    (h : ∀ i≤n, u i=v i) : Odometer.first u n=Odometer.first v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have g := (Odometer.first_spec v n).1
    rw [Odometer.first,Odometer.first,ih (fun i hi => h i (by omega)),h _ (by omega)]

theorem window {x y : Row} {B : Nat} (eq : ∀ i : Int, -(B:Int)≤i → i≤B+143 → x i=y i) :
    view B x=view B y := by
  have a : Beam.left B x=Beam.left B y := by
    apply matchFirst
    intro i h
    exact eq _ (by omega) (by omega)
  have b : Beam.right B x=Beam.right B y := by
    apply matchFirst
    intro i h
    simp only [Beam.trigger]
    rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega)]
  have bound : Beam.right B y≤2*B := (Odometer.first_spec ..).1
  rw [view,view,a,b,observe,observe,eq _ (by omega) (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Seal
