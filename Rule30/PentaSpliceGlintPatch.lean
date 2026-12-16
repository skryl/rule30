import Rule30.PentaSpliceGlintLocal

/-! At tick 13 the generated wire may be left intact or
overwritten. In either case a strip of known cells containing
the wire suffices for the remainder of the block. -/
namespace Rule30.Penta.Splice.Glint
open Packet Rule30.Plan.Packed
set_option Elab.async false
variable {z : Tape} {d c : Bool} {i : Nat} {x : Row}

def start (p b e d c : Bool) :=
  let w := evolve (Chime.start p b e d) 13
  join 1 95 (join 1 92 w (if c then 6 else 2)) (born b d >>> 3)
def size (b d : Bool) := 95+(n b d-3)

private theorem low (h : z.live x i d) (c : Bool) :
    Has (edit x c) (-6) 3 (if c then 6 else 2) := by
  intro j l
  obtain ⟨m,r⟩ := (show (∀u : Bool,(if u then (6:Nat) else 2).testBit 0=false) ∧
      (∀u : Bool,(if u then (6:Nat) else 2).testBit 1=true) by decide)
  have a := lowBits h.read
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · rw [m,edit,if_neg (by decide)]
    exact (m _).symm.trans (a 0 (by decide))
  · rw [r,edit,if_neg (by decide)]
    exact (r _).symm.trans (a 1 (by decide))
  rw [edit,if_pos (by decide : (-6:Int)+↑(2:Nat)= -4)]
  cases c <;> rfl

theorem patched (h : z.live x i d) (c : Bool) :
    Has (edit x c) (-98) (size (z.code i).2 d)
      (start (z.code i).1 (z.code i).2 (z.code (i+1)).2 d c) := by
  let a := Chime.start (z.code i).1 (z.code i).2 (z.code (i+1)).2 d
  have left : Has (edit x c) (-98) 92 (evolve a 13) := by
    have l := (Chime.loaded h).after (m:=92) 13 (by decide)
    intro j g
    rw [edit,if_neg (by omega)]
    exact l j g
  have r := (fed h.read c).2
  rw [identify] at r
  apply (left.append (m:=3) (b:=if c then 6 else 2) (low h c)).append
  intro j g
  rw [r j g]
  dsimp only;congr 1;omega

theorem original (h : z.live x i d) :
    edit x ((z.code i).2 || d)=run x 13 := by
  funext j
  rw [edit]
  split
  next e => subst j;exact (causal h.read).1.symm
  next => rfl

end Rule30.Penta.Splice.Glint
