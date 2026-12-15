import Rule30.DoubleRelayDigitProgram

/-!
Four eight-cell packets encode the label and credit. The high cell
is the extra credit in the transfer and the odd exit at the decision.
Both alternatives for the active label remain available throughout
the unread tape. No simulation of the table is used to load it.
-/
namespace Rule30.Two.RelayDigit
open Feedback
open Feedback.Five (Device State)
open Recurrent

def index (q : Label) : State :=
  if q.1 then (if q.2 then 4 else 3) else (if q.2 then 1 else 0)

def label (s : State) : Label := (decide (3≤s.val),decide (s.val=1 ∨ s.val=4))

theorem identify (q : Label) : label (index q)=q := by
  rcases q with ⟨g,b⟩;cases g <;> cases b <;> rfl

theorem wire (q : Label) : (Five.packet (index q)).testBit 7=q.2 := by
  rcases q with ⟨g,b⟩;cases g <;> cases b <;> rfl

def twist (b : Bool) (q : Label) : Label := (q.1,exit b q)

theorem cancel (b : Bool) (q : Label) : twist b (twist b q)=q := by
  rcases q with ⟨g,c⟩;cases b <;> cases c <;> rfl

def showExit (b : Bool) (s : State) := index (twist b (label s))
def dispatch (p : Table) (b : Bool) (s : State) :=
  index (p.jump (twist b (label s)) (label s).2)

def result (p : Table) (s : State) : State := if p.accept (label s) then 0 else 1
def idle := Device.map id
def select (p : Table) (b : Bool) :=
  (Device.map (showExit b)).seq (idle.seq (Device.map (dispatch p b)))

def command (p : Table) (j : Job) := match j.turn with
  | none => idle
  | some b => select p b

theorem selected (p : Table) (b : Bool) (q : Label) :
    (select p b).action (index q)=index (advance p b q) := by
  rw [select,Device.apply_seq,Device.apply_seq,idle,Device.apply_map,Device.apply_map,
    Device.apply_map,id_eq,dispatch,showExit,identify,identify,cancel];rfl

theorem action (p : Table) (j : Job) (q : Label) :
    (command p j).action (index q)=index (j.apply p q) := by
  unfold command Job.apply
  cases j.turn with
  | none => rw [idle,Device.apply_map];rfl
  | some b => exact selected p b q

theorem cost (p : Table) (j : Job) :
    13*(command p j).cost=j.duration := by
  unfold command Job.duration
  cases j.turn with
  | none => rw [idle,Device.cost_map];rfl
  | some b => simp [select,Device.cost_seq,idle,Device.cost_map]

def slots (j : Job) : Nat :=
  if _a : j.done then 1 else (if j.turn.isSome then 3 else 1)+slots j.next
termination_by j.rank
decreasing_by exact j.decreases (by simp_all)

def train (p : Table) (j : Job) : Device :=
  if _a : j.done then Device.map (result p) else (command p j).seq (train p j.next)
termination_by j.rank
decreasing_by exact j.decreases (by simp_all)

variable {p : Table} {j : Job} {q : Label} {d : Nat} {x z : Row}

theorem width (p : Table) (j : Job) : (train p j).cost=10*slots j := by
  rw [train,slots]
  split
  · rw [Device.cost_map]
  rename_i a
  rw [Device.cost_seq,width p j.next]
  have h := cost p j
  unfold Job.duration at h
  split at h <;> rename_i b <;> simp [b] <;> omega
termination_by j.rank
decreasing_by exact j.decreases (by simp_all)

theorem limited (j : Job) : slots j≤3*j.rank+1 := by
  rw [slots]
  split
  · omega
  rename_i h
  have := j.decreases (by simp_all)
  have := limited j.next
  split <;> omega
termination_by j.rank
decreasing_by exact j.decreases (by simp_all)

def extent (j : Job) (d : Nat) := 10*slots j+106+d
def center (j : Job) (d : Nat) : Int := 6*↑(extent j d)
def board (j : Job) (d : Nat) (x : Row) := Wall.place x (extent j d)

theorem span (p : Table) (j : Job) (d : Nat) :
    (train p j).turns+d=extent j d := by rw [Device.turns,width,extent]

def endTape (d : Nat) := Five.Seal.tape (Line.clock d Wall.stripe)

structure Ready (p : Table) (j : Job) (q : Label) (d : Nat) (x : Row) : Prop where
  live : (train p j).Live x (endTape d) (index q)
  clear : (train p j).Clear d

theorem Ready.credit (a : Ready p j q d x) : board j d x (center j d+7)=q.2 := by
  rw [board,center,Wall.place,show (6:Int)*↑(extent j d)+7-6*↑(extent j d)=7 by omega]
  exact (a.live.data 7 (by decide)).symm.trans (wire q)

theorem Ready.pulse (a : Ready p j q d x) (t : Nat) :
    Five.detector.fires (run (board j d x) t) ↔
      t=13*extent j d+4 ∧ (train p j).action (index q)=0 := by
  rw [board,← span p]
  exact Device.Live.pulse a.live a.clear t

private theorem transfer {r : Row} {k n : Nat} (a : Guard.Clear r (k+n) d) :
    Guard.Clear (frame r k) n d := by
  have f := a.room
  refine ⟨by omega,?_⟩
  intro t l h
  apply a.absent (13*k+t) (by omega)
  intro i lo hi
  have b := h (i+6*(k:Int)) (by omega) (by omega)
  unfold frame at b
  rw [translate,show i+6*(k:Int)-6*k=i by omega,← run_add] at b
  rw [b]
  unfold Wall.stripe
  apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];omega

theorem Ready.next (a : Ready p j q d x) (l : j.done=false) :
    Ready p j.next (j.apply p q) d (frame x (command p j).cost) := by
  obtain ⟨v,g,b⟩ := a
  rw [train,dif_neg (by rw [l];decide)] at v g
  have h := v.split.2
  rw [action] at h
  refine ⟨h,?_,b⟩
  have t := g.other v.base
  rw [Device.turns,Device.cost_seq,Nat.add_assoc] at t
  exact (transfer t).other (fun i hi => (h.base i hi).symm)

theorem movement (p : Table) (l : j.done=false) (d : Nat) :
    extent j d=(command p j).cost+extent j.next d := by
  rw [← span p,← span p,train,dif_neg (by rw [l];decide),Device.turns,Device.cost_seq,
    Device.turns];omega

theorem shift (p : Table) (l : j.done=false) (x : Row) (d : Nat) :
    run (board j d x) j.duration=board j.next d (frame x (command p j).cost) := by
  funext i
  unfold board Wall.place frame
  rw [translate,← cost p j,movement p l]
  congr 1;omega

theorem Ready.early (a : Ready p j q d x) {t : Nat} (l : t<j.duration) :
    ¬Five.detector.fires (run (board j d x) t) := by
  rw [a.pulse]
  have h : 106≤extent j d := by unfold extent;omega
  unfold Job.duration at l
  split at l <;> omega

end Rule30.Two.RelayDigit
