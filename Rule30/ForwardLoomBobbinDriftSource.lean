import Rule30.ForwardLoomBobbinDriftResult

/-! Independent operands can request different phase lists on
one physical binary source. The routing words use only their
given entering and exit histories. Each operand occurs once. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Drift
open Action (act below)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

structure Lane where
  phases : Tape
  data : Tape
  exits : Tape

def Lane.valid (l : Lane) (n : Nat) :=
  l.phases.length=n ∧ act l.data l.phases=l.exits

def Lane.word (l : Lane) := control true l.phases++l.data++control false l.exits
def Lane.out (l : Lane) := below l.data l.phases
def initial (ls : List Lane) := ls.flatMap Lane.word
def answer (ls : List Lane) := ls.flatMap Lane.out
def dataSize (ls : List Lane) := (ls.flatMap Lane.data).length

variable {l : Lane} {n : Nat} {ls : List Lane}

theorem Lane.valid.route (h : l.valid n) : Wait n l.word l.out := by
  have q : l.exits.length=n := by rw [←h.2,Action.length,h.1]
  have a : Sends (flat l.phases.length) (control true l.phases) l.phases [] :=
    erased true _
  have b : Sends l.exits (control false l.exits) (flat l.exits.length) [] :=
    erased false _
  rw [h.1] at a
  rw [q] at b
  have z := (a.join (show Sends l.phases l.data l.exits l.out from ⟨h.2,rfl⟩)).join b
  rw [List.nil_append,List.append_nil] at z
  exact z

theorem Lane.valid.size (h : l.valid n) : l.word.length≤l.data.length+30*((n+1)/2)^3 := by
  have q : l.exits.length=n := by rw [←h.2,Action.length,h.1]
  have a := cost true l.phases
  have b := cost false l.exits
  rw [h.1] at a
  rw [q] at b
  rw [Lane.word,List.length_append,List.length_append]
  omega

theorem parallel (h : ∀l∈ls,l.valid n) : Wait n (initial ls) (answer ls) := by
  induction ls with
  | nil => exact Sends.empty _
  | cons l ls ih =>
    have a := h l (by simp)
    rw [initial,answer,List.flatMap_cons,List.flatMap_cons]
    exact a.route.join (ih (fun j k=>h j (List.mem_cons_of_mem _ k)))

theorem parallel_size (h : ∀l∈ls,l.valid n) :
    (initial ls).length≤dataSize ls+ls.length*(30*((n+1)/2)^3) := by
  induction ls with
  | nil => simp [initial,dataSize]
  | cons l ls ih =>
    have a := (h l (by simp)).size
    have b := ih (fun j k=>h j (List.mem_cons_of_mem _ k))
    rw [initial,dataSize,List.flatMap_cons,List.flatMap_cons,List.length_append,
      List.length_append,List.length_cons,Nat.succ_mul]
    rw [initial,dataSize] at b
    omega

theorem raw_size (w : Tape) : (Spool.input w).length=30*w.length+16 := by
  rw [Spool.input,load.length,List.length_append,Spool.sizePack]
  change 5*(6*w.length+3)+1=_
  omega

theorem raw (h : ∀l∈ls,l.valid n) :
    Spool.tape (Spool.input (initial ls)) n=⟨4,answer ls⟩ := by
  have a := parallel h
  rw [Spool.launch,Spool.held a.1,← flat,a.2]

def board (u v : Tape) (n : Nat) := Spool.input (Spool.span u v++reserve n)

theorem board_size (u v : Tape) (n : Nat) :
    (board u v n).length≤30*(u.length+17+v.length+120*n^3)+16 := by
  have a := reserve_size n
  rw [board,raw_size,Spool.span,List.length_append,List.length_append,List.length_append,
    show Spool.core.length=17 by rfl]
  omega

theorem source {u v : Tape} {k : Nat} (a : Spool.safe false u) (b : Spool.safe true v)
    (h : k≤n) : Spool.tape (board u v n) (4*k)=Spool.view u v (reserve n) k :=
  (prepared n).1.source a b h

theorem discharged {u v : Tape} (n : Nat) (a : Spool.safe false u) (b : Spool.safe true v) :
    Spool.tape (board u v n) (4*n)=Spool.entry (Spool.westAt u n) (Spool.eastAt v n) [] := by
  rw [source a b (Nat.le_refl _),Spool.view,(prepared n).2]

end Rule30.ForwardLoom.Bobbin.Fifo.Drift
