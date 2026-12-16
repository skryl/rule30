import Rule30.CopperLoopDates

/-! Only the quiet target is inverted. Changing just the indicated
initial cell switches to the active branch. -/
namespace Rule30.Copper.Loop
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)

variable (q : Setup) (b : Bool)

def standby := Edge.rewind (plate q.k true) (↑(delay q.k)) (date q)
def start : Row := fun i =>
  if b=false ∧ i=ray q then !(standby q i) else standby q i
def west : Int := 0-41*↑(date q)

theorem stopped (k : Nat) (i : Int) (l : ↑(delay k)<i) : plate k b i=false := by
  rw [upperPart k b _ (by unfold delay at l;omega)]
  have a : ∀ t : Nat, ∀ j : Int, ↑t<j → run anchor t j=false := by
    intro t
    induction t with
    | zero => exact empty
    | succ t ih =>
      intro j hj
      rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
      rfl
  exact a _ _ (by omega)

theorem restored : run (standby q) (date q)=plate q.k true :=
  (Edge.restored (stopped true q.k) _).1

theorem idle : start q true=standby q := by funext i;simp [start]

theorem oneCell (i : Int) : start q false i=(start q true i ^^ decide (i=ray q)) := by
  by_cases e : i=ray q <;> simp [start,e]

theorem intact (i : Int) (l : ray q<i) : start q b i=standby q i := by
  rw [start,if_neg (by omega)]

private theorem bounded {x : Row} {h : Int} (a : ∀ i>h,x i=false)
    (n : Nat) (i : Int) (l : h-↑n<i) : Edge.rewind x h n i=false :=
  (Edge.restored a n).2 0 (Nat.zero_le _) i (by omega)

theorem support (i : Int) (l : roof q<i) : start q b i=false := by
  rw [intact q b _ (by have := strict q;omega)]
  exact bounded (stopped true q.k) (date q) i l

theorem size : Edge.Finite (start q b) := ⟨_,support q b⟩

theorem left : Lower (start q b) (west q) 4 := by
  have h : Lower (run (standby q) (date q)) 0 4 := by rw [restored];exact floor _ _
  intro i
  rw [start,if_neg (by unfold west ray;omega)]
  exact Copper.rewound h i

theorem exposed (i : Int) (l : pos q<i) :
    run (start q b) (entry q) i=medium q i := by
  have e : ∀ j≥i, frame (run (start q b) (entry q)) (lag q) j=frame (medium q) (lag q) j := by
    intro j hj
    rw [frame,←run_add,sum,show j+↑(lag q)=j-↑(entry q)+↑(date q) by have := sum q;omega]
    have z : ray q<j-↑(entry q) := by rw [position] at l;omega
    change frame (start q b) (date q) (j-↑(entry q))=_
    rw [Ruler.same (a:=ray q+1) (fun j hj => intact q b j (by omega)) _ _ (by omega),
      frame,restored,upperPart _ _ _ (by unfold ray at z;omega),frame,medium,evolve,
      show j-↑(entry q)+↑(date q)=j+↑(lag q) by have := sum q;omega]
    rfl
  have m : Edge.Finite (medium q) :=
    ⟨-↑(shift q.k),fun i l => empty _ (by omega)⟩
  exact Edge.previous ((size q b).run _) m e i (by omega)

theorem earlyBlank (t : Nat) (i : Int) (l : roof q+↑t<i) : run (start q b) t i=false := by
  induction t generalizing i with
  | zero => exact support q b i (by omega)
  | succ t ih =>
    rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem top : start q b (roof q)=true := by
  have u := exposed q b (-↑(shift q.k)) (by
    rw [position,←summit];have := strict q;omega)
  have l : medium q (-↑(shift q.k))=true := by
    rw [medium,translated,show -↑(shift q.k)+↑(shift q.k)=(0:Int) by omega]
    exact (Queue.Tower.Sentry.Canal.lower 0 1 0).current
  have j : ∀ n : Nat,run (start q b) n (roof q+↑n)=start q b (roof q) := by
    intro n
    induction n with
    | zero => simp [run]
    | succ n ih =>
      rw [run,step,show roof q+↑(n+1:Nat)-1=roof q+↑n by omega,ih,
        earlyBlank q b _ _ (by omega),earlyBlank q b _ _ (by omega)]
      simp [localRule]
  have a := j (entry q)
  rw [summit,u,l] at a
  exact a.symm

end Rule30.Copper.Loop
