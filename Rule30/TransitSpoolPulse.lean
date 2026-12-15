import Rule30.TransitSpoolBeacon

/-!
An event read from tick zero never misfires between the selected
dates. Each event belongs to a genuine launch of the same finite
program on that same orbit. The gap between passes is unrestricted.
-/
namespace Rule30.Transit.Spool.Table
open Ruler (frame)

variable {k n i t w : Nat} {x : Row} (s : Table k n)

theorem noEarly (h : s.Ready w 0 x) (l : i≤n) (g : s.Mark w i (frame x t)) :
    s.tick i≤t := by
  apply Nat.le_of_not_gt
  intro b
  let r : Int := 2*↑s.height-2*↑(s.date i)
  have ad := s.progress l (Nat.le_refl _)
  have e : ↑s.height≤r := by unfold r height;omega
  have m : 0≤r := by omega
  have z : r<s.width := by unfold r width;omega
  have f := g r m z
  have p := s.sum l
  rw [Ruler.same h _ r m,program,program,←Ruler.add,s.leading _ _ _ e (by unfold r;omega),
    s.leading _ _ _ e (by unfold r;omega),decide_eq_false (by unfold r;omega),
    decide_eq_true (by unfold r;omega)] at f
  contradiction

theorem isolated (h : s.Ready w 0 x) (l : t≤s.tick n) (g : s.Mark w 0 (frame x t)) :
    t=0 := by
  by_cases b : t=0
  · exact b
  let r : Int := 2*↑s.height-2*(↑(s.date 0)+↑t)
  have p := s.sum (Nat.le_refl _)
  have e : ↑s.height≤r := by unfold r height;omega
  have m : 0≤r := by omega
  have z : r<s.width := by unfold r width;omega
  have f := g r m z
  rw [Ruler.same h _ r m,program,←Ruler.add,s.leading _ _ _ e (by unfold r;omega),
    s.leading _ _ _ e (by unfold r;omega),decide_eq_true (by unfold r;omega),
    decide_eq_false (by unfold r;omega)] at f
  contradiction

theorem backward (h : s.Ready w 0 x) (l : i≤n)
    (g : s.Mark w i (frame x (t+s.tick i))) : s.Mark w 0 (frame x t) := by
  have e := (s.exactMark (s.input h _)).mp g
  have a := s.reached l h
  have u : ∀ j≥0, frame x (t+s.tick i) j=frame x (s.tick i) j :=
    fun j v => (e j v).trans (a j v).symm
  have b : Blank x s.width := by simpa only [Ruler.origin] using s.input h 0
  have d := period.long s.width k
  have p := s.bound l
  have q := s.sum l
  intro j v _
  have z := Ruler.same u (period s.width k-s.tick i) j v
  rw [←Ruler.add,←Ruler.add,Nat.add_assoc,Nat.add_sub_of_le (by omega),b.return k t _ (by omega)] at z
  rw [←Nat.zero_add (period s.width k),b.return k 0 _ (by omega),Ruler.origin] at z
  exact z.trans (h _ v)

theorem detects (h : s.Ready w 0 x) (l : i≤n) :
    s.Mark w i (frame x t) ↔
      ∃ u, s.Mark w 0 (frame x u) ∧ t=u+s.tick i := by
  constructor
  · intro g
    have a := s.noEarly h l g
    have p := Nat.sub_add_cancel a
    exact ⟨_,s.backward h l (by rwa [p]),p.symm⟩
  rintro ⟨u,g,rfl⟩
  rw [Ruler.add]
  exact fun j b _ => s.reached l ((s.exactMark (s.input h _)).mp g) j b

end Rule30.Transit.Spool.Table
