import Rule30.PentaSlantDelay

/-! At the first clock departure on every free slot, exchanging
just that moving plate implements the other tag verdict. The
single-cell test separately transmits an edited high. -/
namespace Rule30.Penta.Slant
open HiddenTile
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def Signal (z : Row) (w : Word) (i n : Nat) (x b : Bool) (other : Bool → Word) :=
  ∃ j t,Contact z w j i n x b t ∧
    ∀ c,(∃s,Balance.detector.fires (editRecord z j x t c s)) ↔ drains (other c)

theorem padSplit (p : Word) (b : Bool) (s : Word) (n : Nat) :
    pad n (p++b::s)=p++b::pad n s := by simp [pad]
theorem padLength (p : Word) (b : Bool) (s : Word) : (p++b::s).length=p.length+1+s.length := by
  simp;omega

def frames (u v : Word) := (pad u.length u).length+(pad u.length v).length

theorem west (p : Word) (b : Bool) (s v : Word) :
    let u := p++b::s
    Signal (row u v) (word u v) p.length (frames u v)
      false b (fun c => word (p++c::s) v) := by
  let m := p.length+1+s.length
  have h := westField p b (pad m s) (pad m v)
  dsimp only [Signal,row,word,frames]
  simp only [padLength,padSplit]
  refine ⟨_,_,h.toContact,?_⟩
  intro c
  have z := fixed (p++c::s) v
  rw [row,word,padLength,padSplit] at z
  exact (h.sound c).trans z

theorem east (u p : Word) (b : Bool) (s : Word) :
    let v := p++b::s
    Signal (row u v) (word u v) ((pad u.length u).length+p.length) (frames u v)
      true b (fun c => word u (p++c::s)) := by
  have h := eastField (pad u.length u) p b (pad u.length s)
  dsimp only [Signal,row,word,frames]
  simp only [padSplit,padLength]
  refine ⟨_,_,h.toContact,?_⟩
  intro c
  have z := fixed u (p++c::s)
  rw [row,word,padSplit] at z
  exact (h.sound c).trans z

theorem exact (u v : Word) :
    (Balance.detector.eventually (row u v) ↔ drains (word u v)) ∧
    (¬Balance.detector.eventually (row u v) ↔ Returns (word u v)) ∧
    (∀p b s,u=p++b::s → Signal (row u v) (word u v) p.length (frames u v)
      false b (fun c => word (p++c::s) v)) ∧
    (∀p b s,v=p++b::s → Signal (row u v) (word u v) ((pad u.length u).length+p.length)
      (frames u v) true b (fun c => word u (p++c::s))) := by
  refine ⟨fixed _ _,repeated _ _,?_,?_⟩
  · rintro p b s rfl;exact west _ _ _ _
  rintro p b s rfl;exact east _ _ _ _

end Rule30.Penta.Slant
