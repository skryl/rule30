import Rule30.PentaPostBell
import Rule30.PentaPostRhythm

/-! A raw block arrives from the west of a fixed station. The
eastern half-line can be entirely arbitrary and may include a
preinstalled receiver. Only the block's independence is needed. -/
namespace Rule30.Penta.Post
namespace Entrance
set_option Elab.async false

def observe (i : Int) (x : Row) : Signal := fun d => run x d i

structure Open (rows : Signal → Row) (i : Int) (D n : Nat) : Prop where
  east : ∀u v, ∀z>i-↑D, rows u z=rows v z
  cell : ∀u v, ∀j<n, (∀a<j,u a=v a) →
    (rows u (i-↑(D+j))=rows v (i-↑(D+j)) ↔ u j=v j)

variable {rows : Signal → Row} {i : Int} {D n d : Nat} (h : Open rows i D n)

include h

theorem same (u v : Signal) (s : d<D+n)
    (e : ∀j,D+j≤d → u j=v j) :
    observe i (rows u) d=observe i (rows v) d := by
  apply Buffer.cone
  intro z l _
  by_cases g : i-↑D<z
  · exact h.east u v z g
  let j := (i-z).toNat-D
  rw [show z=i-↑(D+j) by unfold j;omega]
  apply (h.cell u v j (by unfold j;omega) (fun a t => e a (by unfold j at *;omega))).mpr
  exact e _ (by unfold j;omega)

theorem changes (u v : Signal) (s : d<n) (e : ∀j<d,u j=v j) (a : u d≠v d) :
    observe i (rows u) (D+d)≠observe i (rows v) (D+d) := by
  apply (Rhythm.crossing (x:=rows u) (y:=rows v) (i:=i) (D:=D+d) ?_).2
  refine ⟨fun g => a ((h.cell u v d s e).mp g),?_⟩
  intro z l
  by_cases g : i-↑D<z
  · exact h.east u v z g
  let j := (i-z).toNat-D
  have r : j<d := by unfold j;omega
  rw [show z=i-↑(D+j) by unfold j;omega]
  exact (h.cell u v j (Nat.lt_trans r s) (fun b k => e b (by omega))).mpr (e j r)

omit h in
def mask (rows : Signal → Row) (i : Int) (D : Nat) (u : Signal) : Signal :=
  fun j => observe i (rows (clip u j)) (D+j)

omit h in
theorem strict (rows : Signal → Row) (i : Int) (D : Nat) : Prior (mask rows i D) := by
  intro q q' d e
  rw [mask,mask,clipped e]

theorem formula (u : Signal) (s : d<n) :
    observe i (rows u) (D+d)=(u d ^^ mask rows i D u d) := by
  cases z : u d with
  | false =>
    rw [Bool.false_xor,mask]
    apply same h _ _ (by omega)
    intro j e
    by_cases l : j<d
    · exact (prior u l).symm
    rw [show j=d by omega,z,clip,if_neg (by omega)]
  | true =>
    have g := changes h u (clip u d) s (fun j l => (prior _ l).symm)
      (by rw [clip,if_neg (by omega),z];decide)
    rw [mask]
    exact (by decide : ∀a b : Bool, a≠b → a=(true ^^ b)) _ _ g

theorem free (r : Signal) (s : d<n) :
    observe i (rows (wire (mask rows i D) r)) (D+d)=r d := by
  rw [formula h _ s,prescribed (strict ..)]

end Entrance
end Rule30.Penta.Post
