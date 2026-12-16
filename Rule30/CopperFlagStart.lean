import Rule30.CopperFlagLayout

/-! Invert only the quiet target. A single site carries the long-input flag
on both branches. All other initial data and both backgrounds coincide. -/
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
variable (q : Setup) (b : Bool)

def standby := Edge.rewind (plate q.k true) (29-↑(offset q.k)+↑(lag q.k)) (span q)
def start : Row := fun i => if i=pin q then b else standby q i

theorem restored : run (standby q) (span q)=plate q.k true :=
  (Edge.restored (stopped q.k true) _).1

theorem initial : start q b (pin q)=b := by simp [start]

theorem intact (i : Int) (l : pin q<i) : start q b i=standby q i := by
  rw [start,if_neg (by omega)]

theorem oneCell (i : Int) : start q false i=(start q true i ^^ decide (i=pin q)) := by
  by_cases e : i=pin q <;> simp [start,e]

private theorem bounded {x : Row} {h : Int} (a : ∀ i>h,x i=false)
    (n : Nat) (i : Int) (l : h-↑n<i) : Edge.rewind x h n i=false :=
  (Edge.restored a n).2 0 (Nat.zero_le _) i (by omega)

theorem support (i : Int) (l : roof q<i) : start q b i=false := by
  rw [intact _ _ _ (by have := strict q;omega)]
  exact bounded (stopped q.k true) (span q) i (by rw [←sum];unfold roof at l;omega)

theorem left : Lower (start q b) (west q) 4 := by
  have h : Lower (run (standby q) (span q)) 0 4 := by rw [restored];exact (panel _ _).1
  intro i
  rw [start,if_neg (by unfold west pin;omega)]
  exact Copper.rewound h i

theorem exposed (i : Int) (l : pos q.k<i) :
    run (start q b) (entry q) i=medium q.k i := by
  have e : ∀ j≥i, frame (run (start q b) (entry q)) (lag q.k) j=frame (medium q.k) (lag q.k) j := by
    intro j hj
    rw [frame,←run_add,sum,show j+↑(lag q.k)=j-↑(entry q)+↑(span q) by have := sum q;omega]
    have z : pin q<j-↑(entry q) := by rw [position] at l;omega
    change frame (start q b) (span q) (j-↑(entry q))=_
    rw [Ruler.same (a:=pin q+1) (fun j hj => intact q b j (by omega)) _ _ (by omega),
      frame,restored,upper _ _ _ (by unfold pin at z;omega),frame,
      show j-↑(entry q)+↑(span q)=j+↑(lag q.k) by have := sum q;omega]
  have m : Edge.Finite (medium q.k) :=
    ⟨29-↑(offset q.k),fun i l => quietEast _ (by omega)⟩
  have v : Edge.Finite (start q b) := ⟨_,support q b⟩
  exact Edge.previous (v.run _) m e i (by omega)

theorem earlyBlank (t : Nat) (i : Int) (l : roof q+↑t<i) : run (start q b) t i=false := by
  induction t generalizing i with
  | zero => exact support q b i (by omega)
  | succ t ih =>
    rw [run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

end Rule30.Copper.Flag
