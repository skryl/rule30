import Rule30.DoubleRelayFreshPhysical
import Rule30.DoubleRelayMealySwitch

/-! Every head of the two generated digits program has a four-input
truth table. No command contains either live choice. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Dial
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

def select (d m : Word) (z : Bits) (p : Nat) : Bool :=
  if p<4 then [z.1,!z.1,z.2,!z.2][p]! else
  if p<m.length+4 then bit d (p-4) else
  if p=m.length+4 then true else
  if p<m.length+8 then [z.1,z.2,true][p-(m.length+5)]! else
  decide (z=target (p-(m.length+8)))

theorem exactHead (d m : Word) (z : Bits) (e : d.length=m.length) (p : Nat) (l : p<phases m) :
    (queue d m z p).head?=some (select d m z p) := by
  by_cases a : p<4
  · rw [young _ _ _ _ (by omega),select,if_pos a]
    exact (front d z p a).2
  by_cases u : p<m.length+4
  · have h : p-4<d.length := by omega
    have w := delayed d m z (p-4) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at w
    rw [w,List.drop_eq_getElem_cons h,select,if_neg a,if_pos u,bit,List.getElem?_eq_getElem h]
    rfl
  by_cases v : p=m.length+4
  · subst p
    rw [delayed _ _ _ _ (by omega),List.drop_eq_nil_of_le (by omega),select,
      if_neg a,if_neg u,if_pos rfl]
    rfl
  by_cases h : p<m.length+8
  · let i := p-(m.length+5)
    have g := (entrance d m z i (by unfold i;omega)).1
    rw [show m.length+5+i=p by unfold i;omega] at g
    rw [g,select,if_neg a,if_neg u,if_neg v,if_pos h]
    change (Admission.queue [] z i).head?=some ([z.1,z.2,true][i]!)
    have j : i=0 ∨ i=1 ∨ i=2 := by unfold i;omega
    rcases j with j|j|j <;> rw [j] <;> rfl
  have g := (transfer d m z (p-(m.length+8))).1
  rw [Nat.add_sub_of_le (by omega)] at g
  rw [g,select,if_neg a,if_neg u,if_neg v,if_neg h]
  exact (arm _ _ _ (by unfold phases at l;omega)).2

def orient (p : Nat) (z : Bits) := if p=5 then swap z else z

def labelOf (p : Nat) (z : Bits) := pack (orient p z)
def pairOf (p : Nat) (q : State) := orient p (unpack q)

theorem inverse (p : Nat) (z : Bits) : pairOf p (labelOf p z)=z := by
  rw [labelOf,pairOf,unpacked]
  unfold orient
  split <;> rfl

def action (d m : Word) (p : Nat) : Mealy.Instruction :=
  ⟨fun x => select d m (pairOf p x) p,
    fun x => if p+1=phases m then labelOf 0 (next (pairOf p x)) else labelOf (p+1) (pairOf p x)⟩

def program (s : Supply) (n : Nat) :=
  action (old s (n/phases s.later)) s.later (n%phases s.later)

def state (s : Supply) (z : Bits) (n : Nat) :=
  labelOf (n%phases s.later) (spin z (n/phases s.later))

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Dial
