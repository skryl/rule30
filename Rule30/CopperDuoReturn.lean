import Rule30.CopperDuoBase

/-! The two input pins are restored at the same opportunity on all
four branches. The all-high logical input has the full quiet medium. -/
namespace Rule30.Copper.Duo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open Queue.Tower.Sentry.Canal
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)
open QueueVeto.Generated (Match stamp detector captured tested)
open Equal (pin roof west position topPosition strict)

private theorem transfer {x y : Row} {a : Int} {t : Nat}
    (h : Rightmost (frame x t) x a) (e : ∀ i>a, y i=x i) :
    Rightmost (frame y t) y a := by
  constructor
  · by_cases l : y a=x a
    · have s : ∀ i≥a, y i=x i := by
        intro i g
        by_cases p : i=a
        · rw [p];exact l
        exact e _ (by omega)
      rw [Ruler.same s _ _ (by omega),l]
      exact h.1
    have u := (Ruler.front (show Rightmost y x a from ⟨l,e⟩) t).1
    exact (show ∀ i j k m : Bool,i≠j → j≠k → m≠k → i≠m by decide) _ _ _ _ u h.1 l
  intro i l
  rw [Ruler.same (a:=a+1) (fun j hj => e j (by omega)) _ _ (by omega),h.2 _ l,e _ l]

variable (q : Setup) (a b : Bool)

theorem rayed {x : Row} (e : ∀i>pin q,x i=liftRow (Loop.start q true) i) :
    Rightmost (frame x (2^rank q.k)) x (pin q) := by
  have h := (Loop.clock q true 0).change (rank q.k)
  rw [Loop.tap,Clock.row,show (Loop.clock q true 0).P=1 from rfl,Nat.one_mul] at h
  apply transfer _ e
  have v (i : Int) (t : Nat) : frame (liftRow (Loop.start q true)) t i=
      frame (Loop.start q true) t (i-1) := by
    rw [frame,lifted,frame,show i+↑t-1=i-1+↑t by omega]
  constructor
  · rw [v,liftRow,Equal.pin,Int.add_sub_cancel]
    exact h.1
  intro i l
  rw [v,liftRow]
  exact h.2 _ (by unfold Equal.pin at l;omega)

theorem returns {x : Row} (e : ∀i>pin q,x i=liftRow (Loop.start q true) i)
    (i : Int) (l : -268≤i) :
    run x (Loop.span q) i=x (i-↑(Loop.span q)) := by
  have h : Returns x (pin q+1) (2^rank q.k) := fun j g => (rayed q e).2 _ (by omega)
  have z := (h.deep 300).repeatAt q.w 0 (i-↑(Loop.span q)) (by rw [position];omega)
  rw [Nat.add_zero,Ruler.origin] at z
  change frame x (Loop.span q) (i-↑(Loop.span q))=_ at z
  rw [frame,Int.sub_add_cancel] at z
  exact z

theorem prepared (i : Int) (l : -268≤i) :
    standby q (i-↑(Loop.span q))=plate q.k true true i := by
  rw [←returns q (upper q) i l,restored]

theorem idle : start q true true=standby q := by
  have r := contacts (ready q.k true true)
  have m := prepared q 31 (by decide)
  have n := prepared q 29 (by decide)
  rw [←position] at m
  rw [show (29:Int)-↑(Loop.span q)=pin q-2 by rw [position];omega] at n
  funext i
  rw [start]
  split
  · subst i;exact (m.trans r.1).symm
  split
  · subst i;exact (n.trans r.2).symm
  rfl

theorem atRank (i : Int) (l : -268≤i) :
    run (start q a b) (Loop.span q) i=plate q.k a b i := by
  have r := contacts (ready q.k a b)
  rw [returns q (ahead q a b) i l,start,position]
  by_cases u : i=31
  · subst i;rw [if_pos rfl];exact r.1.symm
  rw [if_neg (by omega)]
  by_cases v : i=29
  · subst i;rw [if_pos (by omega)];exact r.2.symm
  rw [if_neg (by omega),prepared _ _ l,unchanged q.k a b _ v u]

theorem received :
    run (start q a b) (Loop.span q) 31=a ∧
    run (start q a b) (Loop.span q) 29=(!b) := by
  rw [atRank q a b 31 (by decide),atRank q a b 29 (by decide)]
  have z := contacts (ready q.k a b)
  rw [Int.zero_add,Int.zero_add] at z
  exact z

end Rule30.Copper.Duo
