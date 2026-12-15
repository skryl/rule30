import Rule30.Plan.Pass

/-!
A marked cyclic tag program with a sparse set of active positions.
Each nonempty appendant is seven bits with one high cell. The
positions 0, 1, 3 have all six nonzero ordered differences modulo
seven. This also handles tapes that end partway through a block.
-/
namespace Rule30.SparseTag

abbrev Bits := List Bool
abbrev Phase := Fin 14
abbrev Token := Option Bool
abbrev Line := List Token

def token : Token → Bits
  | some true  => [true,false,false,false,false,false,false]
  | some false => [false,true,false,false,false,false,false]
  | none       => [false,false,false,true,false,false,false]

def stream (ts : Line) : Bits := ts.flatMap token
def send (q : Phase) : Line :=
  match q.val with
  | 1 | 8 => [some false]
  | 7 => [some true]
  | 10 => [none]
  | _ => []

def program : CTS.Program where
  size := 14
  positive := by decide
  rules q := stream (send q)

def target : Plan.Target where
  prog := program
  mark := ⟨3,by decide⟩
  width := 7
  expands := by decide
  fits := by decide +kernel

abbrev State := CTS.Config program
def atPhase (q : Phase) (u : Bits) : State := ⟨q,u⟩
abbrev Mark (c : State) := target.marked c
abbrev At (c : State) := iterateSource CTS.next c
abbrev Reaches (c : State) := Halts CTS.next Mark c
abbrev Live (q : Phase) (ts : Line) := Reaches (atPhase q (stream ts))

theorem plus (c : State) (m n : Nat) : At c (m+n)=At (At c m) n := by
  induction m generalizing c with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; exact ih _


structure Sweep (i : Phase) (u : Bits) (j : Phase) (v : Bits) (p : Prop) : Prop where
  arrival (w : Bits) : At (atPhase i (u++w)) u.length=atPhase j (w++v)
  alarm (w : Bits) : p ↔ ∃ n<u.length, Mark (At (atPhase i (u++w)) n)

variable {i j k : Phase} {u v a b : Bits} {p q : Prop}

theorem Sweep.iff (s : Sweep i u j v p) (e : p ↔ q) : Sweep i u j v q :=
  ⟨s.arrival,fun w => e.symm.trans (s.alarm w)⟩

theorem Sweep.next (s : Sweep i u j v p) (w : Bits) (n : Nat) :
    At (atPhase i (u++w)) (u.length+n)=At (atPhase j (w++v)) n := by
  rw [plus,s.arrival]

theorem Sweep.join (s : Sweep i u j v p) (t : Sweep j a k b q) :
    Sweep i (u++a) k (v++b) (p ∨ q) := by
  constructor
  · intro w
    rw [List.length_append,List.append_assoc,←List.append_assoc w,s.next,List.append_assoc,t.arrival]
  intro w
  rw [List.length_append,List.append_assoc,s.alarm (a++w),t.alarm (w++v)]
  constructor
  · rintro (⟨n,l,h⟩|⟨n,l,h⟩)
    · exact ⟨n,by omega,h⟩
    exact ⟨u.length+n,by omega,by rw [s.next,List.append_assoc];exact h⟩
  rintro ⟨n,l,h⟩
  by_cases e : n<u.length
  · exact .inl ⟨n,e,h⟩
  rw [show n=u.length+(n-u.length) by omega,s.next,List.append_assoc] at h
  exact .inr ⟨_,by omega,h⟩


theorem Sweep.reach (s : Sweep i u j v p) (w : Bits) :
    Reaches (atPhase i (u++w)) ↔ p ∨ Reaches (atPhase j (w++v)) := by
  rw [s.alarm w]
  constructor
  · rintro ⟨n,h⟩
    by_cases z : n<u.length
    · exact .inl ⟨n,z,h⟩
    change Mark (At _ n) at h
    rw [show n=u.length+(n-u.length) by omega,s.next] at h
    exact .inr ⟨_,h⟩
  rintro (⟨n,_,h⟩|⟨n,h⟩)
  · exact ⟨n,h⟩
  exact ⟨u.length+n,by change Mark (At _ _);rw [s.next];exact h⟩

theorem Sweep.whole (s : Sweep i u j v p) :
    Reaches (atPhase i u) ↔ p ∨ Reaches (atPhase j v) := by
  simpa only [List.append_nil,List.nil_append] using s.reach []

theorem idle (i : Phase) : Sweep i [] i [] False := by
  constructor
  · intro w;rw [List.nil_append,List.append_nil];rfl
  intro w
  simp

theorem drained (i : Phase) : ¬Reaches (atPhase i []) := by
  rintro ⟨n,h⟩
  have e : At (atPhase i []) n=atPhase i [] := by
    clear h
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  change Mark (At _ _) at h
  rw [e] at h
  exact (by cases h.2)

end Rule30.SparseTag
