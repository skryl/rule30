import Rule30.QuickIslandsGroveStreams
import Rule30.QuickIslandsSingle

/-! In the separated layout, changing one independent binary
letter affects only its disjoint patch. The patch exposes the
literal input at a fixed cell. -/
namespace Rule30.Quick.Islands.Grove

theorem piece_order {i j k l : Nat} (a : i<j) (p : Piece i k) (q : Piece j l) : k<l := by
  have b := room i
  have := grows (i+1) j a
  unfold Piece at p q
  omega

theorem site (d : Nat) {w : Data} {i : Nat} (a : i<w.length) :
    let x := (code .apart).row (input d w)
    let j := addr (send d w i)
    x (-↑j)=decide (cell w i=.toggle) ∧ run x j 0=(!(decide (cell w i=.toggle))) := by
  dsimp only
  rw [install,Tag.Layout.install,raw _ _ (Tag.shape _ _),reaches,(ops d a).1]
  exact ⟨rfl,rfl⟩

theorem stable (d : Nat) {w v : Data} {i k : Nat} (l : w.length=v.length)
    (a : i<w.length) (e : cell w i=cell v i) (p : Piece (send d w i) k) :
    (code .apart).row (input d w) (-↑k)=(code .apart).row (input d v) (-↑k) := by
  rw [install,install,Tag.Layout.install,Tag.Layout.install,board,board,row,row,
    Decade.west,Decade.west]
  apply independent _ _ _ k p
  have b : i<v.length := by omega
  have s : send d w i=send d v i := by simp [send,Tag.secondSlot,size,l]
  rw [(ops d a).1,s,(ops d b).1,e]

private theorem other (u v : Data) (a b : Bool) (k : Nat) (e : k≠4*u.length) :
    Tag.bit (pack (u++digit a::v)) k=Tag.bit (pack (u++digit b::v)) k := by
  induction u generalizing k with
  | nil =>
    cases k with
    | zero => exact False.elim (e rfl)
    | succ n => cases a <;> cases b <;> rfl
  | cons c u ih =>
    have l : (symbol c).length=4 := by cases c <;> rfl
    rw [List.length_cons] at e
    rw [List.cons_append,List.cons_append,pack,pack]
    by_cases p : k<4
    · simp only [Tag.bit,List.getElem?_append_left (by omega : k<(symbol c).length)]
    have q := ih (k-4) (by omega)
    unfold Tag.bit at *
    rwa [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),l]

theorem confined (d : Nat) (u v : Data) (a b : Bool) (k : Nat)
    (p : ¬Piece (send d (u++digit a::v) u.length) k) :
    (code .apart).row (input d (u++digit a::v)) (-↑k)=
      (code .apart).row (input d (u++digit b::v)) (-↑k) := by
  let w := u++digit a::v
  let y := u++digit b::v
  have n : w.length=y.length := by simp [w,y]
  have g : (coded d w).length=(coded d y).length := by rw [size,size,n]
  have l : 4*u.length<(coded d w).length := by rw [size];simp [w];omega
  rw [install,install,Tag.Layout.install,Tag.Layout.install]
  apply (Tag.isolated g l k).2
  · unfold Tag.location
    rw [if_neg (by omega),if_neg (by omega)]
    exact p
  intro j _ h
  unfold coded record
  rw [n]
  simp only [w,y,List.append_assoc,List.cons_append]
  exact other u _ _ _ _ h

end Rule30.Quick.Islands.Grove
