import Rule30.CopperFlagHeader

/-! Rank K + 1 sits on the one literal pin. A common 700-cell strip
return recovers the transmitter in either polarity. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Loop (Setup translated evolve)
open Watched.Control.Motion.Vault (Ray.walk)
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

private theorem ahead {x : Row} (t s : Nat) :
    run (frame x t) s=frame (run x s) t := by
  funext i
  have z := congrFun (Ruler.add x t s) (i-↑s)
  rw [frame,frame,Int.sub_add_cancel,Int.natCast_add,
    show i-↑s+(↑t+↑s)=i+↑t by omega,Nat.add_comm t s,run_add] at z
  exact z.symm

variable (q : Setup) (b : Bool)

theorem reference : Rightmost (frame (medium q.k) (128*2^rank q.k)) (medium q.k) (pos q.k) := by
  have h : Rightmost (frame anchor (128*2^rank q.k)) anchor (ref.tap (rank q.k)) :=
    ref.change _
  constructor
  · rw [medium,Loop.move,translated,pos,Int.sub_add_cancel]
    exact h.1
  intro i l
  rw [medium,Loop.move,translated]
  exact h.2 _ (by unfold pos at l;omega)

theorem unitTap : (unit q b).tap (rank q.k)=pin q := by
  have d := transfer (reference q) (exposed q b)
  have f := ((unit q b).change (rank q.k)).after (entry q)
  rw [Clock.row,show (unit q b).P=128 from rfl,ahead] at f
  have a := f.unique d
  rw [position] at a
  omega

theorem rayed :
    Rightmost (frame (start q b) (128*2^rank q.k)) (start q b) (pin q) := by
  have f := (unit q b).change (rank q.k)
  rw [unitTap] at f
  exact f

theorem returns {x : Row} (h : Rightmost (frame x (128*2^rank q.k)) x (pin q))
    (i : Int) (l : -668≤i) :
    run x (span q) i=x (i-↑(span q)) := by
  have e : Returns x (pin q+1) (128*2^rank q.k) := fun j g => h.2 _ (by omega)
  have z := (e.deep 700).repeatAt q.w 0 (i-↑(span q)) (by unfold pin;omega)
  rw [Nat.add_zero,Ruler.origin] at z
  change frame x (span q) (i-↑(span q))=_ at z
  rw [frame,Int.sub_add_cancel] at z
  exact z

theorem prepared (i : Int) (l : -668≤i) :
    standby q (i-↑(span q))=plate q.k true i := by
  have z := transfer (y:=standby q) (rayed q true)
    (fun j g => (intact q true j g).symm)
  rw [←returns q z i l,restored]

theorem idle : start q true=standby q := by
  have m := prepared q 31 (by decide)
  rw [contact] at m
  funext i
  rw [start]
  split
  · subst i;exact m.symm
  rfl

theorem atRank (i : Int) (l : -668≤i) :
    run (start q b) (span q) i=plate q.k b i := by
  rw [returns q (rayed q b) i l,start,pin]
  by_cases u : i=31
  · subst i;rw [if_pos rfl,contact]
  rw [if_neg (by omega),prepared _ _ l,same _ b _ u]

theorem received : run (start q b) (span q) 31=b := by
  rw [atRank _ _ _ (by decide),contact]

end Rule30.Copper.Flag
