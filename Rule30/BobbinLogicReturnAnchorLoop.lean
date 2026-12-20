import Rule30.BobbinLogicReturnAnchorSpill

/-! Collapse a cycle of control-word equations to one anchor search.
An intermediate output may prepend a fixed word for a neighboring
register. Its effect is removed from the next prescribed history.
A separate check ensures the required prefix was present at that cut. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Anchor
open Action (act below)
open Drift (Sends)
set_option Elab.async false

structure Leg where
  enter : Tape
  leave : Tape
  extra : Tape

def Leg.before (a b : Leg) := act (Action.inv b.enter.length a.extra) b.enter

theorem Leg.ready (a b : Leg) : act a.extra (a.before b)=b.enter := by
  rw [before,←Action.append]
  exact (Action.inverse a.extra b.enter b.enter.length rfl).2

def Leg.next (a b : Leg) : Leg :=
  ⟨a.enter++a.before b,a.leave++b.leave,below a.extra (a.before b)++b.extra⟩

def Leg.applies (a : Leg) (w v : Tape) := Sends a.enter w a.leave (a.extra++v)
def Leg.sized (a : Leg) := a.leave.length=a.enter.length

variable {a b : Leg} {u v w : Tape}

theorem Leg.join (h : a.applies w u) (k : b.applies u v) : (a.next b).applies w v := by
  constructor
  · simp only [next,Action.extend,h.1,h.2,Action.append,ready,k.1]
  simp only [next,Action.below.append,h.2,Action.below.product,ready,k.2,List.append_assoc]

theorem Leg.split (g : a.sized) (e : below w a.enter=a.extra++u)
    (h : (a.next b).applies w v) : a.applies w u ∧ b.applies u v := by
  have p := h.1
  have q := h.2
  simp only [next,Action.extend,e,Action.append,ready] at p
  simp only [next,Action.below.append,e,Action.below.product,ready,List.append_assoc] at q
  have r := List.append_inj p ((Action.length _ _).trans g.symm)
  exact ⟨⟨r.1,e⟩,r.2,List.append_cancel_left q⟩

def combine : List Leg → Leg
  | [] => ⟨[],[],[]⟩
  | a::l => a.next (combine l)

def steps : List Leg → Tape → Tape → Prop
  | [],w,v => w=v
  | a::l,w,v => ∃u,a.applies w u ∧ steps l u v

def cuts : List Leg → Tape → Prop
  | [],_ => True
  | a::l,w => ∃u,below w a.enter=a.extra++u ∧ cuts l u

theorem collapse (l : List Leg) (g : ∀a∈l,a.sized) (w v : Tape) :
    steps l w v ↔ cuts l w ∧ (combine l).applies w v := by
  induction l generalizing w with
  | nil => simp [steps,cuts,combine,Leg.applies,Sends,act,below]
  | cons a l ih =>
    rw [steps,cuts,combine]
    have h := ih (fun b d => g b (List.mem_cons_of_mem _ d))
    constructor
    · rintro ⟨u,p,q⟩
      obtain ⟨e,f⟩ := (h u).mp q
      exact ⟨⟨u,p.2,e⟩,Leg.join p f⟩
    rintro ⟨⟨u,p,q⟩,e⟩
    obtain ⟨i,j⟩ := Leg.split (g a (List.mem_cons_self ..)) p e
    exact ⟨u,i,(h u).mpr ⟨q,j⟩⟩

def Candidate (a : Leg) (w : Tape) :=
  if a.extra=[] then Path a.enter w a.leave else Emit a.enter w a.leave a.extra

theorem candidate (a : Leg) (w : Tape) : Candidate a w ↔ a.applies w w := by
  unfold Candidate Leg.applies
  split
  next e => rw [e,List.nil_append,exact]
  next e =>
    refine ⟨Emit.sound,fun h => emit h ?_⟩
    intro z
    have f := h.2
    rw [z,(Sends.empty _).2,List.append_nil] at f
    exact e f.symm

theorem loop (l : List Leg) (g : ∀a∈l,a.sized) (w : Tape) :
    steps l w w ↔ cuts l w ∧ Candidate (combine l) w := by
  rw [candidate,collapse l g]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Anchor
