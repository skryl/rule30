import Rule30.PentaInputReach

/-! Once a moving pulse has cleared the sender, later changes
on the whole eastern half-line cannot catch the protected part.
The bound below is in ordinary laboratory coordinates. -/
namespace Rule30.Penta.Slant.Difference.Input
open HiddenTile
open HiddenTile.Pace hiding phase
open HiddenTile.Pace.Piece
set_option Elab.async false

abbrev Film := Nat → Row

/-- Rows are in right-moving coordinates. At every ordinary site
strictly below c the evolution must be Rule 30. -/
def Free (f : Film) (c : Int) :=
  ∀ (t : Nat) (i : Int), i+↑(t+1)<c → f (t+1) i=Ruler.frame (f t) 1 i

def shift (f : Film) (n : Nat) : Film := fun t => f (n+t)

theorem clone {x y : Row} {a j : Int} {u k : Nat} (w : Strip x j k u)
    (h : ∀i<a,y i=x i) (l : j+↑k≤a) : Strip y j k u := by
  intro i hi
  rw [h _ (by omega)]
  exact w _ hi

theorem below {x y : Row} {a j : Int} {p : Nat} {bs : List Piece}
    (g : Cold x j p bs) (h : ∀i<a,y i=x i) (l : j≤a) : Cold y j p bs := by
  induction bs generalizing p j with
  | nil => trivial
  | cons b bs ih =>
    rw [Cold] at g ⊢
    exact ⟨clone g.1 h (by omega),ih g.2 (by omega)⟩

variable {f : Film} {c j : Int} {m : Nat}

theorem Free.shifted (g : Free f c) (n : Nat) : Free (shift f n) (c-↑n) := by
  intro t i l
  exact g (n+t) i (by omega)

/-- The advancing table remains correct under arbitrary later
edits at ordinary sites c and larger. -/
theorem Free.strip (g : Free f c) (p : j+31≤c)
    (h : Hot (f 0) j (track (m+1))) {t : Nat} (l : t≤68) :
    Cold (f t) (j-78) t (track m) ∧
      (table middle t).On (f t) (j-78) := by
  induction t with
  | zero =>
    rw [track,Balance.blanks,List.replicate_succ,List.cons_append] at h
    exact h.enter
  | succ t ih =>
    obtain ⟨z,k,hk,w⟩ := ih (by omega)
    have b := List.all_eq_true.mp (checked middle t l) k (List.mem_range.mpr hk)
    rw [Book.test,Bool.and_eq_true,decide_eq_true_eq] at b
    rw [←Ruler.origin (f t)] at w z
    rw [show Pace.phase middle+t=t by change 0+t=t;omega] at b
    have next := z.next (w.trim b.1.1 b.1.2)
    obtain ⟨v,hv,ok⟩ := Book.sound b.2 w
    have d : ∀i<c-↑(t+1),f (t+1) i=Ruler.frame (f t) 1 i :=
      fun i a => g t i (by omega)
    have kmax : (table middle (t+1)).width v+(t+1)≤109 :=
      reach ⟨t+1,by omega⟩ ⟨v,hv⟩
    exact ⟨below next d (by omega),v,hv,clone ok d (by omega)⟩

theorem Free.next (g : Free f c) (p : j+31≤c) (h : Hot (f 0) j (track (m+1))) :
    Hot (shift f 68 0) (j-78) (track m) := by
  obtain ⟨a,b⟩ := g.strip p h (Nat.le_refl 68)
  exact ⟨a.phase_eq (by decide),b⟩

end Rule30.Penta.Slant.Difference.Input
