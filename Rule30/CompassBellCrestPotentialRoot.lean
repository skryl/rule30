import Rule30.CompassBellCrestPotentialWrite

/-!
Start from one input slot with the prefix residue. Digits of a
base-width address then select one child each.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential.Law
open Plan (Target Slot erase pack)
open Pulse (Word)
open Aligned (colours originPhase residue)

variable {p : Target} (a : Law p)

def seed (w : Word) (i : Nat) : SlotKey p :=
  let b := Aligned.shift p (residue p w.length) (charge a.weight (tags (p:=p) (w.take i)))
  w[i]?.map (fun x => ((residue p i,b),x))

private theorem indexed (q r : p.Phase) (w : Word) (i : Nat) :
    (a.ink q r (w.map some))[i]?.getD none=
      w[i]?.map (fun x => ((Aligned.shift p q i,
        Aligned.shift p r (charge a.weight (colours p q (w.take i)))),x)) := by
  induction w generalizing q r i with
  | nil => simp [ink]
  | cons b w ih =>
    cases i with
    | zero =>
      rw [List.take_zero,colours,show charge a.weight []=0 from rfl,
        Aligned.still p q 0 (Nat.zero_mod _),Aligned.still p r 0 (Nat.zero_mod _)]
      rfl
    | succ i =>
      simp only [List.map_cons,ink,List.getElem?_cons_succ,List.take_succ_cons,
        colours,Aligned.increment,ih]
      cases b with
      | false => rfl
      | true =>
        simp only [if_true,show ∀ u,charge a.weight (q::u)=a.weight q+charge a.weight u
          from fun _ => rfl,add]

theorem root (w : Word) (i : Nat) :
    (a.tagged (p.start w))[i]?.getD none=a.seed w i := by
  simp only [tagged,Aligned.sourcePhase,Target.start,Plan.erase_pack]
  cases w with
  | nil =>
    cases i with
    | zero => rfl
    | succ i => simp [ink,seed,pack]
  | cons b w =>
    have l : max 1 (b::w).length=(b::w).length := Nat.max_eq_right (by simp)
    simp only [pack,l,Nat.sub_self,List.replicate_zero,List.append_nil]
    exact a.indexed _ _ _ _

variable (e : p.Phase)

def digit (z : SlotKey p) (j : Nat) : SlotKey p := (a.output e z)[j]?.getD none

def path (w : Word) : Nat → Nat → SlotKey p
  | 0, i => a.seed w i
  | d+1, i => a.digit e (path w d (i/p.width)) (i%p.width)

theorem empty (j : Nat) : a.digit e none j=none := by
  simp [digit,output,List.getElem?_replicate]
  split <;> rfl

theorem child (u : List (SlotKey p)) (i j : Nat) (l : j<p.width) :
    (u.flatMap (a.output e))[p.width*i+j]?.getD none=a.digit e (u[i]?.getD none) j := by
  induction u generalizing i with
  | nil => simp [empty]
  | cons z u ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,List.getElem?_append_left (by rw [width];exact l)]
      rfl
    | succ i =>
      rw [Nat.mul_succ,List.getElem?_append_right (by rw [width];omega),width,
        show p.width*i+p.width+j-p.width=p.width*i+j by omega]
      exact ih i

theorem lookup (u : List (SlotKey p)) (i : Nat) :
    (u.flatMap (a.output e))[i]?.getD none=
      a.digit e (u[i/p.width]?.getD none) (i%p.width) := by
  have g := p.expands
  have v := a.child e u (i/p.width) (i%p.width) (Nat.mod_lt _ (by omega))
  rw [Nat.div_add_mod] at v
  exact v

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential.Law
