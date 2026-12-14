import Rule30.TransitPanelPair
import Rule30.TransitFrontRegister

/-!
All eight lower triples and every finite deeper word occur together
at recurring handoffs on the very same orbit. Every sufficiently far
carry ray works as the shared D. The eight-level offset makes room
for the periodic observation calendar.
-/
namespace Rule30.Transit.Panel.Pair
open Ruler Arithmetic
open Center (Edge)
open Front (Rays)

variable {x : Row} {a b : Int} {p : Nat} {r : Nat → Int} {v : Bridge}

theorem calendar (v : Bridge) (n d : Nat) :
    bottom v (n+256*d)=bottom v n+v.p*256*d := by
  have q : Loop (v.wire upper lower) 16 := v.periodic upper_loop lower_loop
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,Nat.mul_succ (v.p*256),
      show n+(256*d+256)=256+(n+256*d) by omega]
    rw [bottom,Bridge.receive,show 256+(n+256*d)+1=16*16+(n+256*d+1) by omega,
      (v.down.calendar (v.wire upper lower) _ q).1,v.low.2.2.1]
    unfold bottom Bridge.receive at ih ⊢
    rw [show 16*16=256 by decide]
    omega

private theorem far (h : Rays x p r) (i : Nat) : r (i+8)<r i-3 := by
  have a := h.lower i
  have b : r (i+2)<r (i+1) := h.lower (i+1)
  have c : r (i+3)<r (i+2) := h.lower (i+2)
  have d := h.earlier (i:=i+3) (j:=i+8) (by omega)
  omega

/-- The command dates have fixed offsets modulo 256 visits. Choose
an offset for a lower triple, then choose a later appearance of that
very command for the high word. All later matching visits recur. -/
theorem recurring (i : Nat) (h : Rays v.x p r) (atLevel : v.At v.x (r i) (p*2^i))
    (u : Data) (m : Nat) (w : Tape) :
    ∃ n z, n<16 ∧ z<2^m ∧ ∀ d,
      let q := n+256*(z+2^m*d)
      let row := frame v.x (bottom v q)
      frame v.x (v.send upper q) v.j=u.a ∧ read row v.j=u ∧
        ∀ k<m, row (r (i+8+k))=w k := by
  obtain ⟨n,f⟩ := all v.ready u
  let z := Front.find v.x p r (i+8) (bottom v n.val) w m
  refine ⟨n.val,z,n.isLt,(h.finds _ _ _ _).1,fun d => ?_⟩
  let k := z+2^m*d
  have t : bottom v (n.val+256*k)=bottom v n.val+p*2^(i+8)*k := by
    rw [calendar,atLevel.2.2,Nat.pow_add,← Nat.mul_assoc p]
  have same : read (frame v.x (bottom v (n.val+256*k))) v.j=u := by
    rw [t,← f,read,read,cells,cells]
    have a := far h i
    have b := atLevel.2.1
    rw [h.right _ _ _ (by omega : r (i+8)<v.j),
      h.right _ _ _ (by omega : r (i+8)<v.j-1),
      h.right _ _ _ (by omega : r (i+8)<v.j-2),
      h.right _ _ _ (by omega : r (i+8)<v.j-3)]
  refine ⟨?_,same,fun j l => ?_⟩
  · rw [← v.ready.handoff upper lower]
    exact congrArg Data.a same
  rw [show bottom v (n.val+256*(z+2^m*d))=_ from t]
  exact h.appears _ _ _ _ _ _ l

theorem complete (e : Edge x a) (stop : ∀ k>b, x k=false) :
    ∃ r, Rays x 1 r ∧ ∀ i : Nat, b+1410051≤a+↑i →
      ∃ v : Bridge, v.At x (r i) (2^i) := by
  obtain ⟨r,h,z⟩ := Front.finite e stop 1 (by decide)
  refine ⟨r,h,fun i u => ?_⟩
  have hi : Far a (r i+3) := by
    have := h.upper i
    have := z 0
    unfold Far
    omega
  simpa only [Nat.one_mul] using Bridge.address e h i hi

end Rule30.Transit.Panel.Pair
