import Rule30.HiddenTileSpruceFire

/-! The alternating stripe released below the copied bit covers
the first detector cell forever. This also handles all four
single-contact edits, including the final generated head. -/
namespace Rule30.HiddenTile.Spruce
open Restart (Bar)

def Clean (x : Row) (r : Int) := ∀ i≤r,x i=stripe i

variable {x : Row} {r : Int} {d j t : Nat}

theorem Clean.stays (h : Clean x r) (e : r%2=0) (t : Nat) : Clean (run x t) r := by
  intro i hi
  have p : Bar x 0 (i-↑t) r := fun k _ l => h k l
  have z := p.move e t i (by omega) hi
  rwa [Nat.zero_add] at z

theorem Clean.growth (h : Clean x r) (e : r%2=0) : Clean (run x 9) (r+2) := by
  intro i hi
  have p : Bar x 0 (i-11) r := fun k _ l => h k l
  exact p.grow e (by omega) i (by omega) hi

theorem Clean.reach (h : Clean x (-1834)) (n : Nat) :
    Clean (run x (9*n)) (-1834+2*↑n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ,run_add,show (-1834:Int)+2*↑(n+1)= -1834+2*↑n+2 by omega]
    exact ih.growth (by omega)

theorem Clean.clear (h : Clean x (-1834)) (l : 3456≤t) :
    ¬detector.fires (run x t) := by
  have z : Clean (run x 3456) (-1066) := h.reach 384
  have p := z.stays (by decide) (t-3456) (-1066) (by decide)
  rw [←run_add,show 3456+(t-3456)=t by omega] at p
  intro g
  have u : run x t (-1066)=false := fires.mp g 0 (by decide)
  exact Bool.false_ne_true (u.symm.trans p)

theorem Clean.flip (h : Clean x (-1834)) (e : -1834<r) :
    Clean (Mast.flip x r) (-1834) := by
  intro i hi
  rw [Mast.flip,if_neg (by omega)]
  exact h _ hi

theorem cleaned (h : Plate.Lower x) : Clean (run x 1834) (-1834) :=
  fun i hi => Plate.after h i (by omega)

theorem launched (b : Bool) : Clean (run (load b) 6157) (-1834) := by
  have p := cleaned (x:=run (load b) 4323) (Pine.Ready.output (installed b)).2
  rwa [←run_add] at p

theorem continues (x : Row) (d : Nat) (r : Int) (t : Nat) (a : d≤t) (u : Nat) :
    edit x d r (t+u)=run (edit x d r t) u := by
  rw [edit,edit,if_neg (by omega),if_neg (by omega),←run_add,show t+u-d=t-d+u by omega]

theorem initialEdits :
    Clean (edit (load true) 6 72 6157) (-1834) ∧
    Clean (edit (load true) 790 849 6157) (-1834) := by
  have a := cleaned (x:=edit (load true) 6 72 4323) (Pine.Ready.writer (installed true)).2
  have b := cleaned (x:=edit (load true) 790 849 4323) (Pine.Ready.child (installed true)).2
  rw [←continues _ _ _ 4323 (by decide)] at a b
  exact ⟨a,b⟩

theorem lateEdits :
    Clean (edit (load true) 6157 (-1149) 6157) (-1834) ∧
    Clean (edit (load true) 6255 (-1056) 6255) (-1834) := by
  have b := (launched true).stays (by decide) 98
  rw [←run_add] at b
  rw [edit,edit,if_neg (by decide),if_neg (by decide),Nat.sub_self]
  exact ⟨(launched true).flip (by decide),b.flip (by decide)⟩

theorem shut {a : Nat} (h : Clean (edit (load true) d r a) (-1834))
    (l : d≤a) (u : a≤6255) (s : r= -12000+↑d+↑j)
    (q : Plate.scan false d j 9800 0 (Plate.full true)=true) (t : Nat) :
    ¬detector.fires (edit (load true) d r t) := by
  by_cases e : t<9800
  · exact fun f => Bool.false_ne_true ((checkedPrefix s q e).mp f).1
  have g := h.clear (by omega : 3456≤t-a)
  rwa [←continues _ _ _ a l,show a+(t-a)=t by omega] at g

end Rule30.HiddenTile.Spruce
