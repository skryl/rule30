import Rule30.WatchHeadWalkPanel

/-!
The two records of slot zero are ordinary physical cells at every
handoff. Their gate is valid for all settings of the records and
three control bits, even off the canonical orbit. In particular
two independent bank choices are present in the actual local map.
-/
namespace Rule30.HeadWalk
open Packet (Has agree evolve)
open Plan.Packed (join)
open Quad.Glider (after)
open HeadRates (shift)
open Ruler (frame)

def pack (a c d x y : Bool) : Nat :=
  48*a.toNat+8*c.toNat+4*d.toNat+2*x.toNat+y.toNat

structure Gate (x z : Row) : Prop where
  clock : z (-1)=(!x (-1))
  matchPair : z (-2)=z (-1)
  arm : z (-3)=(x (-3) ^^ !x (-1))
  control : z (-4)=(x (-4) ^^ !(x (-1) && x (-3)))
  left : z (-5)=(x (-5) ^^ (x (-1) && !x (-4)))
  right : z (-6)=(x (-6) ^^ (if x (-1) then x (-4) else x (-3)))

variable {x z : Row} {n t : Nat}

private theorem six (e : x (-2)=x (-1)) :
    Has x (-6) 6 (pack (x (-1)) (x (-3)) (x (-4)) (x (-5)) (x (-6))) := by
  have g : ∀ a c d l r : Bool,∀ i : Fin 6,
      (pack a c d l r).testBit i.val=
       if i.val=0 then r else if i.val=1 then l else if i.val=2 then d else
       if i.val=3 then c else a := by decide +kernel
  intro i hi
  rw [g _ _ _ _ _ ⟨i,hi⟩]
  dsimp only
  split
  · congr 1;omega
  split
  · congr 1;omega
  split
  · congr 1;omega
  split
  · congr 1;omega
  by_cases a : i=4
  · rw [a];exact e.symm
  congr 1;omega

theorem gate (a : ready x) (e : x (-2)=x (-1)) : Gate x (frame x 24) := by
  have g : ∀ u c d l r : Bool,
      agree 6 (evolve (join 1 6 (pack u c d l r) head) 24)
        (pack (!u) (c ^^ !u) (d ^^ !(u && c)) (l ^^ (u && !d))
          (r ^^ (if u then d else c)))=true := by decide +kernel
  have p := (after ((six e).append a) 24 (m:=6) (by decide)).replace
    (Nat.le_refl _) (g _ _ _ _ _)
  have w : ∀ u c d l r : Bool,
      (pack u c d l r).testBit 5=u ∧ (pack u c d l r).testBit 4=u ∧
      (pack u c d l r).testBit 3=c ∧ (pack u c d l r).testBit 2=d ∧
      (pack u c d l r).testBit 1=l ∧ (pack u c d l r).testBit 0=r := by decide +kernel
  obtain ⟨h,i,j,k,l,r⟩ := w (!x (-1)) (x (-3) ^^ !x (-1))
    (x (-4) ^^ !(x (-1) && x (-3))) (x (-5) ^^ (x (-1) && !x (-4)))
    (x (-6) ^^ (if x (-1) then x (-4) else x (-3)))
  exact ⟨(p 5 (by decide)).symm.trans h,(p 4 (by decide)).symm.trans
    (i.trans (h.symm.trans (p 5 (by decide)))),(p 3 (by decide)).symm.trans j,
    (p 2 (by decide)).symm.trans k,(p 1 (by decide)).symm.trans l,
    (p 0 (by decide)).symm.trans r⟩

theorem register (n : Nat) :
    source n (-2)=source n (-1) ∧ source n (-5)=record mode n 0 false ∧
    source n (-6)=record mode n 0 true := by
  have g : ∀ j : Fin 32,
      (panel (j.val+1)).testBit 7=(panel (j.val+1)).testBit 8 ∧
      (panel (j.val+1)).testBit 4=path true j.val false ∧
      (panel (j.val+1)).testBit 3=path true j.val true := by decide +kernel
  have a := g ⟨n%32,by omega⟩
  simp only [record,bit_zero,cell,owner,show decide (0%2=1)=false by decide,
    modes.1,Bool.xor_false,source]
  change train.phase _ (-↑(2:Nat))=train.phase _ (-↑(1:Nat)) ∧
    train.phase _ (-↑(5:Nat))=_ ∧ train.phase _ (-↑(6:Nat))=_
  rw [panel_at _ 2 (by decide) (by decide),panel_at _ 1 (by decide) (by decide),
    panel_at _ 5 (by decide) (by decide),panel_at _ 6 (by decide) (by decide)]
  simp only [panel,path,show (n%32+1)%32=(n+1)%32 by omega,show n%32%8=n%8 by omega] at a ⊢
  exact a

theorem Machine.literal (h : Machine x t n) :
    Gate (shift x t) (shift (run x 24) (t+24:Nat)) ∧
    x (-5+↑t)=record mode n 0 false ∧ x (-6+↑t)=record mode n 0 true := by
  change Gate _ _ ∧ shift x t (-5)=_ ∧ shift x t (-6)=_
  rw [h.row,h.step.row,advance]
  exact ⟨gate (ready_all _) (register n).1,(register n).2⟩

theorem Gate.choose (g : Gate x z) (a : x (-1)=true) :
    z (-5)=(x (-5) ^^ !x (-4)) ∧ z (-6)=(x (-6) ^^ x (-4)) := by
  simp [g.left,g.right,a]

end Rule30.HeadWalk
