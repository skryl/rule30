import Rule30.TrackSpoolDuoTrace

/-! Two scans run side by side in the two carry bits. Only
one initial symbol and a fixed hypothesis about a broadcast
enter the action word for that symbol. -/
namespace Rule30.TrackSpool.Duo
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
open Quad (Q)
set_option Elab.async false
set_option maxHeartbeats 1700000

structure Action where
  lo : Bool
  hi : Bool → Bool

def advance (u : Action) (q : Q) : Q := ⟨q.lo ^^ u.lo,q.hi ^^ u.hi q.lo⟩

variable {α β : Type}
def scan (u : Sym α → Action) (q : Q) : List (Sym α) → Q
  | [] => q
  | s::v => scan u (advance (u s) q) v
def output (u : Sym α → Action) (f : Q → Sym α → List β) (q : Q) :
    List (Sym α) → List β
  | [] => []
  | s::v => f q s ++ output u f (advance (u s) q) v

variable (a : Alphabet α) (c : Controller α) {v : List (Sym α)} {w : List α}

def label : Sym α → Kind
  | .cell _ x | .shadow x => c.kind x
  | _ => .localStep
def headline (v : List (Sym α)) := label c (v.headD Sym.last)
def action (g : Bool) (s : Sym α) : Action :=
  ⟨event c s,fun b => carry c false (expandAt a c ⟨label c s,g⟩ b s)⟩

theorem firstKind {s : Sym α} (d : Packed true w (s::v)) (l : s≠.junk) :
    headline c (s::v)=Track.kind c w := by
  cases d with
  | junk => contradiction
  | shadow | cell => rfl

theorem ignore (n : Nat) : carry c false (List.replicate n Sym.junk)=false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,carry];exact ih

theorem localAction (m : Mode) (s : Sym α) (q : Q) (h : Aligned c m.kind (s::v)) :
    (advance (action a c m.broadcast s) q).hi=
      carry c q.hi (expandAt a c m q.lo s) := by
  rw [advance,action,carryXor]
  dsimp only
  congr 1
  rcases m with ⟨k,g⟩
  cases s with
  | cell b x =>
    have d := h b x List.mem_cons_self
    rw [label,d]
  | shadow _ | junk | guard | last =>
    simp [expandAt,Track.expand,Track.parts,carry,carryAppend,ignore,event]

theorem low (g : Bool) (q : Q) (v : List (Sym α)) :
    (scan (action a c g) q v).lo=carry c q.lo v := by
  induction v generalizing q with
  | nil => rfl
  | cons s v ih => rw [scan,ih];rfl

theorem high (m : Mode) (q : Q) (d : Aligned c m.kind v) :
    (scan (action a c m.broadcast) q v).hi=carry c q.hi (walk c (expandAt a c m) q.lo v) := by
  induction v generalizing q with
  | nil => rfl
  | cons s v ih =>
    rw [scan,ih _ (fun b x u => d b x (List.mem_cons_of_mem _ u)),localAction a c m s q d,
      walk,carryAppend];rfl

def firstTable (m : Mode) (q : Q) (s : Sym α) := writeAt a c m q.lo s
def secondTable (m n : Mode) (q : Q) (s : Sym α) :=
  walk c (writeAt a c n) q.hi (expandAt a c m q.lo s)

theorem one (m : Mode) (g : Bool) (q : Q) (v : List (Sym α)) :
    output (action a c g) (firstTable a c m) q v=walk c (writeAt a c m) q.lo v := by
  induction v generalizing q with
  | nil => rfl
  | cons s v ih => rw [output,ih];rfl

theorem two (m n : Mode) (q : Q) (d : Aligned c m.kind v) :
    output (action a c m.broadcast) (secondTable a c m n) q v=
      walk c (writeAt a c n) q.hi (walk c (expandAt a c m) q.lo v) := by
  induction v generalizing q with
  | nil => rfl
  | cons s v ih =>
    rw [output,ih _ (fun b x u => d b x (List.mem_cons_of_mem _ u)),localAction a c m s q d,
      walk,walkAppend];rfl

end Rule30.TrackSpool.Duo
