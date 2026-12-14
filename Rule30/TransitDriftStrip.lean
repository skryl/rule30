import Rule30.TransitDriftCross
import Rule30.Packet

/-!
A finite check for the remaining bounded interval of possible starts.
Bits are indexed by right-moving ray. Each tick a detector can stay
on its ray or move one or two indices down. Keep every such path
avoiding b on both test inputs.
-/
namespace Rule30.Transit.Drift
open Packet (Has evolve)
open Plan.Packed (ones)

def paint (b : Bool) (W A B t : Nat) :=
  if b then (evolve A t ||| evolve B t) ^^^ ones W
  else evolve A t &&& evolve B t

def spread (v : Nat) := v ||| (v >>> 1) ||| (v >>> 2)

def mask (b : Bool) (W A B T : Nat) : Nat → Nat
  | 0 => (ones W ^^^ ones (2*T)) &&& paint b W A B 0
  | t+1 => spread (mask b W A B T t) &&& paint b W A B (t+1)

theorem spread_ok {v i j : Nat} (lo : i≤j) (hi : j≤i+2)
    (a : v.testBit j=true) : (spread v).testBit i=true := by
  rw [spread,Nat.testBit_or,Nat.testBit_or,Nat.testBit_shiftRight,
    Nat.testBit_shiftRight,Bool.or_eq_true,Bool.or_eq_true]
  rcases show j=i ∨ j=1+i ∨ j=2+i by omega with e|e|e <;> rw [e] at a
  · exact .inl (.inl a)
  · exact .inl (.inr a)
  exact .inr a

variable {r : Nat → Int} {x y : Row} {L W A B T : Nat} {b : Bool}

def atRay (r : Nat → Int) (L t : Nat) := (r t+L-t).toNat

theorem remains (p : Walk r) (lo : 2*(T:Int)≤r 0+L) (hi : r 0+L<W)
    (left : Has x (-↑L) (W+2*T) A) (right : Has y (-↑L) (W+2*T) B)
    (avoid : ∀ t≤T, run x t (r t)≠b ∧ run y t (r t)≠b) (t : Nat) (ht : t≤T) :
    2*(T-t:Int)≤r t+L-t ∧ r t+L-t<W ∧
      (mask b W A B T t).testBit (atRay r L t)=true := by
  have c (u : Nat) (h : u≤T) (f : (0:Int)≤r u+L-u) (g : r u+L-u<W) :
      (paint b W A B u).testBit (atRay r L u)=true := by
    have l := left.after (m:=W) u (by omega) (atRay r L u) (by unfold atRay;omega)
    have v := right.after (m:=W) u (by omega) (atRay r L u) (by unfold atRay;omega)
    rw [show -(L:Int)+u+↑(atRay r L u)=r u by unfold atRay;omega] at l v
    obtain ⟨a,d⟩ := avoid u h
    cases b
    · rw [paint,if_neg (by decide),Nat.testBit_and,l,v,
        Bool.eq_not_of_ne a,Bool.eq_not_of_ne d];rfl
    rw [paint,if_pos rfl,Nat.testBit_xor,Nat.testBit_or,Plan.Packed.ones_bit,
      l,v,Bool.eq_not_of_ne a,Bool.eq_not_of_ne d,
      decide_eq_true (by unfold atRay;omega)];rfl
  induction t with
  | zero =>
    refine ⟨by omega,by omega,?_⟩
    rw [mask,Nat.testBit_and,c _ ht (by omega) (by omega),Nat.testBit_xor,
      Plan.Packed.ones_bit,Plan.Packed.ones_bit,decide_eq_true (by unfold atRay;omega),
      decide_eq_false (by unfold atRay;omega)]
    rfl
  | succ t ih =>
    obtain ⟨a,d,m⟩ := ih (by omega)
    have := p t
    refine ⟨by omega,by omega,?_⟩
    rw [mask,Nat.testBit_and,c _ ht (by omega) (by omega),Bool.and_true]
    exact spread_ok (by unfold atRay;omega) (by unfold atRay;omega) m

theorem strip {F : Row → Prop} (p : Walk r)
    (l : 2*(T:Int)≤r 0+L) (u : r 0+L<W)
    (left : Has x (-↑L) (W+2*T) A) (right : Has y (-↑L) (W+2*T) B)
    (fx : F x) (fy : F y) (z : mask b W A B T T=0) : Sees r F b := by
  apply Classical.byContradiction
  intro h
  have t := (remains p l u left right
    (fun t _ => ⟨fun q => h ⟨x,fx,t,q⟩,fun q => h ⟨y,fy,t,q⟩⟩) T (by omega)).2.2
  rw [z] at t
  simp at t

end Rule30.Transit.Drift
