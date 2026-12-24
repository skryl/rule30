import Rule30.QueueDialPrismRecord

/-! A writer with no rear address, width or lap count. It takes
the first-visit stream, an empty-tail flag, and one bit. The latter
selects which record launches the first chase. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Prism
open Pulse (Word)
open Tint (Packet power)
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

def write (feed : Feed) (s : Nat) (empty bit : Bool) (t : Nat) :=
  if empty then
    ∃u,first feed (s+1) u ∧ (if bit then first feed (u+1) t else mirror s u t)
  else
    ∃r u v a,first feed s r ∧ first feed (r+1) u ∧ first feed (u+1) v ∧
      mirror s (if bit then r else u) a ∧ mirror a v t

def push (feed : Feed) (s : Nat) (empty : Bool) : Word → Nat → Prop
  | [],t => t=s
  | b::v,t => ∃a,write feed s empty b a ∧ push feed a false v t

variable (p : CTS.Program) (w : Word)

/-- Width r occurs in the invariant, never as an argument to the writer. -/
def ready (s r : Nat) (empty : Bool) :=
  if empty then s=2*r ∧ ∃i,s=power p w i
  else s≤r ∧ r<2*s ∧ ∃i,r=power p w i

theorem vacant (s r : Nat) (b : Bool) (h : ready p w s r true) (t : Nat) :
    write (Tint.output p w) s true b t ↔ t=s+r*(4+2*b.toNat) := by
  obtain ⟨e,g⟩ := h
  rw [write,if_pos rfl]
  have y := another p w s g
  cases b
  · simp only [consecutive p w s g, Bool.false_eq_true, if_false, Bool.toNat_false]
    constructor
    · rintro ⟨_,rfl,m⟩
      have := (returned _ _ _ (by omega)).mp m;omega
    exact fun l => ⟨_,rfl,(returned _ _ _ (by omega)).mpr (by omega)⟩
  simp only [consecutive p w s g, if_true, Bool.toNat_true]
  constructor
  · rintro ⟨_,rfl,m⟩
    have := (consecutive p w _ y _).mp m;omega
  exact fun l => ⟨_,rfl,(consecutive p w _ y _).mpr (by omega)⟩

theorem occupied (s r : Nat) (b : Bool) (h : ready p w s r false) (t : Nat) :
    write (Tint.output p w) s false b t ↔ t=s+r*(4+2*b.toNat) := by
  obtain ⟨e,k,g⟩ := h
  rw [write,if_neg Bool.false_ne_true]
  have y := another p w r g
  have l : s≤(if b then r else r*2) := by split <;> omega
  constructor
  · rintro ⟨i,u,v,a,f,z,d,m,n⟩
    obtain rfl := (record p w _ _ g e k i).mp f
    obtain rfl := (consecutive p w _ g _).mp z
    obtain rfl := (consecutive p w _ y _).mp d
    have := (returned _ _ _ l).mp m
    have := (returned _ _ _ n.1).mp n
    cases b <;> simp_all only [Bool.toNat_true,Bool.toNat_false,if_true,Bool.false_eq_true,
      if_false] <;> omega
  intro u
  let q := if b then r else r*2
  let a := 2*q-s
  refine ⟨r,r*2,r*2*2,a,(record p w _ _ g e k _).mpr rfl,
    (consecutive p w _ g _).mpr rfl,(consecutive p w _ y _).mpr rfl,
    (returned _ _ _ l).mpr (by unfold a q;omega),?_⟩
  have d : a≤r*2*2 := by unfold a q;split <;> omega
  rw [returned _ _ _ d]
  unfold a q
  cases b <;> simp at u ⊢ <;> omega

theorem written (s r : Nat) (empty b : Bool) (h : ready p w s r empty) (t : Nat) :
    write (Tint.output p w) s empty b t ↔ t=s+r*(4+2*b.toNat) := by
  cases empty
  · exact occupied p w s r b h t
  exact vacant p w s r b h t

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Prism
