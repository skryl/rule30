import Rule30.FrontAbsolute
import Rule30.PulseCuts

/-!
Track a finite strip in a right-moving frame. At its left boundary
the same two sites supply exactly the same inputs during each operation.
This lets the next instruction be prepared independently of the signal.
-/
namespace Rule30.Rotor.Front.Pulse
open Ruler

def Mark (s : Class) (a w k : Nat) (y : Row) :=
  (∀ i : Nat, 1302+a≤i → i<k → y (-4750-↑a+i)=w.testBit i) ∧
  Guard s y (-4750-↑a+k)

def SharedAs (ref : Nat) (y : Row) (q n : Nat) :=
  ∀ i<n, ∀ j : Nat, j<2 →
    frame y i (-3448+j)=(evolve ref (q+i)).testBit (1302+j)

abbrev Shared := SharedAs approachWord

def Change (a b w v k l : Nat) :=
  k+b=l+a ∧ LowEq (w >>> (1302+a)) (v >>> (1302+b)) (k-(1302+a))

def Present (s : Class) (w k i : Nat) :=
  i<s.count ∧ ((w >>> k) &&& mask s.width)=s.word i

def samePins (w v h : Nat) : Nat → Bool
  | 0 => true
  | n+1 => decide (((w >>> h) &&& 3)=((v >>> 1302) &&& 3)) && samePins (E w) (E v) h n

def TestAs (ref : Nat) (s : Class) (a p q w k n i : Nat) :=
  1302+a≤k ∧ Present s w k i ∧ 1304+a≤line (p+n) ∧
  samePins w (evolve ref q) (1302+a) n=true

abbrev Test := TestAs approachWord

instance (a b w v k l : Nat) : Decidable (Change a b w v k l) := by unfold Change;infer_instance
instance (s : Class) (w k i : Nat) : Decidable (Present s w k i) := by unfold Present;infer_instance
instance (ref : Nat) (s : Class) (a p q w k n i : Nat) : Decidable (TestAs ref s a p q w k n i) := by
  unfold TestAs;infer_instance

variable {s t : Class} {x y : Row} {a b w v k l n m p q i : Nat}

theorem Mark.change (h : Mark s a w k y) (c : Change a b w v k l) :
    Mark s b v l y := by
  obtain ⟨e,d⟩ := c
  constructor
  · intro r lo hi
    have z := d.read (r-(1302+b)) (by omega)
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      show 1302+b+(r-(1302+b))=r by omega,
      ← h.1 _ (by omega) (by omega),
      show -4750-(a:Int)+↑(1302+a+(r-(1302+b)):Nat)= -4750-↑b+r by omega] at z
    exact z
  rw [show -4750-(b:Int)+l= -4750-↑a+k by omega];exact h.2

theorem Shared.combine (h : Shared y q n) (d : Shared (frame y n) (q+n) m) :
    Shared y q (n+m) := by
  intro r hi j hj
  by_cases lt : r<n
  · exact h _ lt _ hj
  have z := d (r-n) (by omega) _ hj
  rw [← add,show n+(r-n)=r by omega,show q+n+(r-n)=q+r by omega] at z
  exact z

theorem samePins.read (h : samePins w v k n=true) (r : Nat) (hr : r<n)
    (j : Nat) (hj : j<2) :
    (evolve w r).testBit (k+j)=(evolve v r).testBit (1302+j) := by
  induction n generalizing w v r with
  | zero => omega
  | succ n ih =>
    rw [samePins,Bool.and_eq_true,decide_eq_true_eq] at h
    cases r with
    | zero =>
      have z := congrArg (fun z : Nat => z.testBit j) h.1
      dsimp only at z
      rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
          show 3=Rule30.Plan.Packed.ones 2 by rfl,
          Rule30.Plan.Packed.ones_bit,decide_eq_true hj,Bool.and_true,Bool.and_true] at z
      exact z
    | succ r => exact ih h.2 _ (by omega)

def packedRow (a w : Nat) : Row := fun j => w.testBit (j+4750+a).toNat

theorem fromRow (a w : Nat) : Packed (packedRow a w) (-4750-↑a) w := by
  intro j
  rw [packedRow,show ((-4750-(a:Int)+j+4750+a).toNat)=j by omega]

private theorem Present.guard (h : Present s w k i) (a : Nat) :
    Guard s (packedRow a w) (-4750-↑a+k) := by
  refine ⟨i,h.1,fun j hj => ?_⟩
  rw [show -4750-(a:Int)+k+j= -4750-↑a+↑(k+j:Nat) by omega,fromRow a w,
      ← h.2,Nat.testBit_and,Nat.testBit_shiftRight,
      show mask s.width=Rule30.Plan.Packed.ones _ by rfl,
      Rule30.Plan.Packed.ones_bit,decide_eq_true hj,Bool.and_true]

theorem Mark.cross {ref : Nat} (h : Mark s a w k y) (path : Route s t p w k n l)
    (e : TestAs ref s a p q w k n i) (endBound : 1302+a≤l) :
    Mark t a (evolve w n) l (frame y n) ∧ SharedAs ref y q n := by
  obtain ⟨first,pres,last,pins⟩ := e
  let u := packedRow a w
  let z : Row := fun j => if j< -3448 then u j else y j
  have flow (d : Nat) (j : Int) (lo : -3448≤j) :
      frame z d j=frame y d j := by
    apply light_cone
    intro i a b;exact if_neg (by omega)
  have rel : Bond s u z (-4750-↑a+k) := by
    refine ⟨?_,pres.guard a,?_⟩
    · intro j hj
      dsimp only [z]
      split
      · rfl
      change packedRow a w j=y j
      rw [packedRow,← h.1 _ (by omega) (by omega),
        show -4750-(a:Int)+↑(j+4750+a).toNat=j by omega]
    obtain ⟨r,hr,nxt⟩ := h.2
    exact ⟨r,hr,fun j hj => (if_neg (by omega)).trans (nxt _ hj)⟩
  obtain ⟨fin,corridor⟩ := path _ _ _ (fromRow a w) rel
  constructor
  · constructor
    · intro j hj hlt
      rw [← flow _ _ (by omega),← fin.1 _ (by omega),(fromRow a w).after]
    obtain ⟨r,hr,nxt⟩ := fin.2.2
    exact ⟨r,hr,fun j hj => (flow _ _ (by omega)).symm.trans (nxt _ hj)⟩
  intro r hr j hj
  have z : -3448+↑j< -4750-(a:Int)+↑(line (p+r)) := by unfold line at *;omega
  rw [← flow _ _ (by omega),← corridor _ hr _ z,
      show (-3448:Int)+j= -4750-↑a+↑(1302+a+j:Nat) by omega,
      (fromRow a w).after,evolve_add ref q]
  exact samePins.read pins _ hr _ hj

theorem Mark.travel (h : Mark s a w k y) (path : Route s t p w k n l)
    (e : Test s a p q w k n i) (endBound : 1302+a≤l) :
    Mark t a (evolve w n) l (frame y n) ∧ Shared y q n :=
  h.cross path e endBound

end Rule30.Rotor.Front.Pulse
