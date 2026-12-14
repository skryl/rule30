import Rule30.RayListenCross
import Rule30.TransitPostCode

/-!
Every permitted pair of operations can be seen with any two starting
bits and arbitrary values on a further finite section of the register.
Throughout and after the pair each finite section evolves by an
invertible map. Decoding this map uses the chosen reference phase.
-/
namespace Rule30.Listen
open Ruler (frame)
open Arithmetic (Tape Unitriangular Agree)
open Transit.Front (Rays)
open Transit
open Center (Edge)

variable {x : Row} {r : Nat → Int} {l j : Int} {t i p : Nat} {s u a b c d : Bool}

theorem Two.later (v : Two x j t s u a b c d) (h : Clock x j p) (m : Nat)
    (keep : ∀ f, frame x (f+2*p*m) (j-2)=frame x f (j-2)) :
    Two x j (t+2*p*m) s u a b c d := by
  refine ⟨?_,v.2.1.later h m,?_⟩
  · rw [slots,keep,show t+2*p*m+1=t+1+2*p*m by omega,keep]
    exact v.1
  rw [show t+2*p*m+1+lag a b=t+1+lag a b+2*p*m by omega]
  exact v.2.2.later h m

theorem Two.repeats (h : Rays x 1 r)
    (v : Two x (r (i+1)) t s u a b c d) (q : Nat) :
    Two x (r (i+1)) (t+2^(i+4)*q) s u a b c d := by
  have eq : 2^(i+4)*q=2*2^(i+1)*(4*q) := by
    rw [show i+4=i+1+3 by omega,Nat.pow_add]
    rw [Nat.mul_comm 2 (2^(i+1)),← Nat.mul_assoc _ 4 q,Nat.mul_assoc _ 2 4]
  rw [eq]
  apply v.later (listening h i)
  intro f
  have low : r (i+4)<r (i+1)-2 := by
    have e : r (i+2)<r (i+1) := h.lower (i+1)
    have f : r (i+3)<r (i+2) := h.lower (i+2)
    have g : r (i+4)<r (i+3) := h.lower (i+3)
    omega
  rw [← eq]
  simpa only [Nat.one_mul] using h.right (i+4) f q low

theorem independent (h : Rays x 1 r) (e : Edge x l) (far : r (i+1)-2+196608≤l)
    (s u : Bool) (legal : Legal a b c d) :
    ∃ t, ∀ offset len (w : Tape), ∃ m, m<2^len ∧ ∀ q,
      let z := t+2^(i+4)*(m+2^len*q)
      Two x (r (i+1)) z s u a b c d ∧
        ∀ k<len, frame x (z+offset) (r (i+4+k))=w k := by
  obtain ⟨t,_,_,v⟩ := crossing e far s u legal
  refine ⟨t,fun offset len w =>
    ⟨_,(h.finds (i+4) (t+offset) len w).1,fun q => ⟨v.repeats h _,?_⟩⟩⟩
  intro k lt
  rw [Nat.add_right_comm]
  simpa only [Transit.Front.sample,Nat.one_mul] using h.appears (i+4) (t+offset) len q w k lt

theorem transport (h : Rays x 1 r) (i t u : Nat) :
    let f := Transit.Front.sample x 1 r (i+4) t
    let g := Transit.Front.sample x 1 r (i+4) u
    Unitriangular (Post.convert f g) ∧
      (∀ q, Post.convert f g (f q)=g q) ∧
      (∀ w, Post.convert g f (Post.convert f g w)=w) ∧
      (∀ len w q, Agree len (g q) w → Agree len (f q) (Post.convert g f w)) := by
  have both (z : Nat) : Ruler.Tapped.Flow.Digital (Transit.Front.sample x 1 r (i+4) z) :=
    fun k q => h.invert (i+4) z q k
  refine ⟨Post.convert.unit (both t) (both u),Post.convert.spec (both t) (both u),
    Post.convert.undo (both t) (both u),fun len w q eq => ?_⟩
  have v := (Post.convert.unit (both u) (both t)).preserve eq
  rw [Post.convert.spec (both u) (both t)] at v
  exact v

end Rule30.Listen
