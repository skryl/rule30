import Rule30.Plan.Pass

/-! A 24-command cyclic tag table. U tokens come in triples,
C in pairs. The two residues are visible at the E token. When the
ternary residue disagrees, a perpetual G replaces E. -/
namespace Rule30.ForwardLoom.Sieve

abbrev Bits := List Bool
abbrev Phase := Fin 24
inductive Token where
  | U | C | E | G
  deriving DecidableEq
open Token

def lit (n j : Nat) := List.replicate j false ++ true::List.replicate (n-j-1) false

def token : Token → Bits
  | U => lit 8 0
  | C => lit 12 1
  | E => lit 24 2
  | G => lit 24 3

def send (q : Phase) : List Token :=
  match q.val with
  | 0 | 12 => [U]
  | 1 | 9 | 17 => [C]
  | 2 => [E]
  | 3 | 7 | 11 | 15 | 19 | 23 | 10 | 18 => [G]
  | _ => []

def stream (ts : List Token) := ts.flatMap token

def program : CTS.Program where
  size := 24
  positive := by decide
  rules q := stream (send q)

def target : Plan.Target where
  prog := program
  mark := ⟨22,by decide⟩
  width := 24
  expands := by decide
  fits := by decide +kernel

abbrev State := CTS.Config program
def atPhase (q : Phase) (u : Bits) : State := ⟨q,u⟩
abbrev Mark (c : State) := target.marked c
abbrev At (c : State) := iterateSource CTS.next c
abbrev Reaches (c : State) := Halts CTS.next Mark c
def advance (q : Phase) : Phase := ⟨(q.val+1)%24,by omega⟩
def guard (q : Phase) (b : Bool) := decide (q.val=22) && b

structure Trace where
  phase : Phase
  queue : List Token
  alarm : Bool

def scan (q : Phase) : Bits → Trace
  | [] => ⟨q,[],false⟩
  | b::bs =>
    let r := scan (advance q) bs
    ⟨r.phase,(if b then send q else [])++r.queue,guard q b || r.alarm⟩

theorem plus (c : State) (m n : Nat) : At c (m+n)=At (At c m) n := by
  induction m generalizing c with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih => rw [Nat.succ_add];exact ih _

def Walk (s : State) (i : Nat) (c : State) :=
  At s i=c ∧ ∀j<i,¬Mark (At s j)

theorem Walk.compose {s c d : State} {i j : Nat} (a : Walk s i c) (b : Walk c j d) :
    Walk s (i+j) d := by
  refine ⟨by rw [plus,a.1,b.1],?_⟩
  intro k l
  by_cases g : k<i
  · exact a.2 _ g
  rw [show k=i+(k-i) by omega,plus,a.1]
  exact b.2 _ (by omega)

theorem Walk.live {s c : State} {i : Nat} (a : Walk s i c) (l : c.tape≠[]) :
    ∀ k<i,¬CTS.halted (At s k) := by
  intro k h t
  have f (u : Nat) : At (At s k) u=At s k := by
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [At,iterateSource,show CTS.next (At s k)=At s k by rw [CTS.next,t]]
      exact ih
  apply l
  rw [←a.1,show i=k+(i-k) by omega,plus,f]
  exact t

def Sweep (i : Phase) (u : Bits) (j : Phase) (v : Bits) :=
  ∀ w, Walk (atPhase i (u++w)) u.length (atPhase j (w++v))

theorem idle (q : Phase) : Sweep q [] q [] := by
  intro w
  rw [List.nil_append,List.append_nil]
  exact ⟨rfl,by intro _ l;simp at l⟩

variable {i j k : Phase} {u v a b : Bits}

theorem Sweep.join (s : Sweep i u j v) (t : Sweep j a k b) :
    Sweep i (u++a) k (v++b) := by
  intro w
  have h := s (a++w)
  rw [List.append_assoc] at h
  rw [List.append_assoc,List.length_append,←List.append_assoc w]
  exact h.compose (t (w++v))

theorem Sweep.pass (s : Sweep i u j v) :
    Walk (atPhase i u) u.length (atPhase j v) := by simpa using s []

theorem one (q : Phase) (b : Bool) (h : guard q b=false) :
    Sweep q [b] (advance q) (stream (if b then send q else [])) := by
  intro w
  constructor
  · cases b
    · change atPhase (advance q) w=atPhase (advance q) (w++[])
      rw [List.append_nil]
    rfl
  intro n l z
  change n<1 at l
  rw [show n=0 by omega] at z
  change Mark (atPhase q ([b]++w)) at z
  have e : q.val=22 := congrArg Fin.val z.1
  have k : b=true := Option.some.inj z.2
  simp [guard,e,k] at h

theorem check (q : Phase) (w : Bits) (h : (scan q w).alarm=false) :
    Sweep q w (scan q w).phase (stream (scan q w).queue) := by
  induction w generalizing q with
  | nil => exact idle _
  | cons b bs ih =>
    simp only [scan,Bool.or_eq_false_iff] at h
    have g := (one q b h.1).join (ih (advance q) h.2)
    simp only [scan,stream,List.flatMap_append]
    exact g

end Rule30.ForwardLoom.Sieve
