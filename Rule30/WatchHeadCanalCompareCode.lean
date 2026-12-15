import Rule30.WatchHeadCanalCompareControl

/-! A single encoding for each comparison, with the same period
on both sides and exactly two exceptional cells. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare

abbrev Arg := List Bool → Nat

def east : Period :=
  ⟨List.ofFn (fun i : Fin 533 => slab.testBit i.val),by rw [List.length_ofFn];decide⟩

theorem read (n : Nat) : east.read n=slab.testBit (n%533) := by
  simp only [east,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]

def width (m n : Nat) := 533*(max m n + 1)

def panel (o : Op) (f g : Arg) : Encoding where
  left := wall
  right := east
  start _ := 1
  data w := List.ofFn (fun i : Fin (width (f w) (g w)) => board o (f w) (g w) (1+↑i.val))

private theorem outside (o : Op) (m n : Nat) (i : Int)
    (h : i≤0 ∨ ↑(width m n)<i) :
    board o m n i=base i := by
  obtain ⟨p,q,r⟩ := offsets o
  rw [literal,if_neg]
  unfold firstPort secondPort origin
  unfold width at h
  omega

theorem installed (o : Op) (f g : Arg) (w : List Bool) :
    (panel o f g).row w=board o (f w) (g w) := by
  funext i
  rw [Encoding.row]
  dsimp only [panel]
  simp only [List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  by_cases e : i<1
  · rw [if_pos e,wall_read,outside _ _ _ i (Or.inl (by omega)),
      show i=origin 0-↑(1-i-1).toNat by unfold origin;omega]
    rw [intact]
    congr 1
    unfold origin
    omega

  rw [if_neg e]
  split
  · congr 1
    omega
  rename_i q
  rw [read,outside _ _ _ i (Or.inr (by omega)),base]
  apply congrArg (Nat.testBit slab)
  unfold width at q ⊢
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare
