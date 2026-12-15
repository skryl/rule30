import Rule30.ForwardLoomCyclicAlarm

/-!
A family with no initially marked symbol. The first marked one is
generated. Its source step depends on the position of the first
positive letter, even at fixed input width. All-zero messages of
positive length have unboundedly growing, permanently silent runs.
-/
namespace Rule30.ForwardLoom.Latch.Cyclic
open CTS (next initial)
open Quick.Seven.Library.Steer.Motor.Signal (heard matchAt)

def blocks : Word → Word
  | [] => []
  | a::u => a :: (!a) :: false :: blocks u

def childrenOf : Word → Word
  | [] => []
  | a::u => (if a then entry 0 else entry 1) ++ childrenOf u

def blanks (k : Nat) := List.replicate k false

abbrev runSource (c : State) := iterateSource next c
def source (u : Word) := initial target.prog (blocks u)

theorem block_length (w : Word) : (blocks w).length=3*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [blocks,List.length_cons,ih];omega

theorem blocks_append (u v : Word) : blocks (u++v)=blocks u++blocks v := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [blocks,ih]

theorem children_append (u v : Word) :
    childrenOf (u++v)=childrenOf u++childrenOf v := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [childrenOf,ih,List.append_assoc]

theorem blank_children (k : Nat) : childrenOf (blanks k)=blocks (blanks (2*k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show blanks (k+1)=false::blanks k by simp [blanks,List.replicate_succ],
      childrenOf,ih,show blanks (2*(k+1))=false::false::blanks (2*k) by
        simp [blanks,Nat.mul_succ,List.replicate_succ]]
    rfl

structure Silent (c d : State) (n : Nat) : Prop where
  done : runSource c n=d
  quiet : ∀ i<n, ¬target.marked (runSource c i)

variable {c d e : State} {m n : Nat}

theorem advance (c : State) (m n : Nat) :
    runSource c (m+n)=runSource (runSource c m) n := by
  induction m generalizing c with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih => rw [Nat.succ_add];exact ih _

theorem Silent.join (h : Silent c d m) (g : Silent d e n) : Silent c e (m+n) := by
  refine ⟨by rw [advance,h.done,g.done],?_⟩
  intro i hi
  by_cases lo : i<m
  · exact h.quiet i lo
  rw [show i=m+(i-m) by omega,advance,h.done]
  exact g.quiet _ (by omega)

theorem triple (a : Bool) (v : Word) :
    Silent (initial target.prog (a::(!a)::false::v))
      (initial target.prog (v++(if a then entry 0 else entry 1))) 3 := by
  constructor
  · cases a <;> simp [runSource,iterateSource,next,initial,target,entry]
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · intro h; exact (by decide : (0:Fin 3)≠2) h.1
  · intro h; exact (by decide : (1:Fin 3)≠2) h.1
  intro h
  cases a <;> exact (by decide : (some false:Option Bool)≠some true) h.2

theorem pass (u v : Word) :
    Silent (initial target.prog (blocks u++v)) (initial target.prog (v++childrenOf u))
      (3*u.length) := by
  induction u generalizing v with
  | nil =>
    rw [childrenOf,List.append_nil]
    exact ⟨rfl,fun i hi => by simp at hi⟩
  | cons a u ih =>
    have q := triple a (blocks u++v)
    rw [List.append_assoc] at q
    have h := q.join (ih (v++(if a then entry 0 else entry 1)))
    rw [List.append_assoc] at h
    rw [blocks,childrenOf,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact h

theorem original (w : Word) :
    Silent (source w) (initial target.prog (childrenOf w)) (3*w.length) := by
  simpa [source] using pass w []

theorem subsequent (k : Nat) (v : Word) :
    Silent (initial target.prog (childrenOf (blanks k++true::v)))
      (initial target.prog (entry 0++childrenOf v++childrenOf (blanks (2*k)))) (6*k) := by
  rw [children_append,blank_children,childrenOf,if_pos rfl]
  have e := pass (blanks (2*k)) (entry 0++childrenOf v)
  rwa [show 3*(blanks (2*k)).length=6*k by simp [blanks];omega] at e

theorem finale (v : Word) :
    Silent (initial target.prog (entry 0++v)) ⟨target.mark,[true]++v⟩ 2 := by
  refine ⟨rfl,?_⟩
  intro i hi
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · intro h; exact (by decide : (0:Fin 3)≠2) h.1
  intro h; exact (by decide : (1:Fin 3)≠2) h.1

def first (k : Nat) (v : Word) := 3*(blanks k++true::v).length + 6*k + 2

theorem generated (k : Nat) (v : Word) :
    let w := blanks k++true::v
    let t := first k v
    target.marked (runSource (source w) t) ∧
    (∀ i<t, ¬target.marked (runSource (source w) i)) ∧
    heard ((machine n).row (blocks w)) := by
  have h := (original (blanks k++true::v)).join (subsequent k v)
  rw [List.append_assoc (entry 0)] at h
  have z := h.join (finale _)
  have p : target.marked (runSource (source (blanks k++true::v)) (first k v)) := by
    rw [first,z.done]
    exact ⟨rfl,rfl⟩
  exact ⟨p,z.quiet,(exact_halt _ _).mpr ⟨_,p⟩⟩

theorem doubled (k : Nat) :
    runSource (source (blanks k)) (3*k)=source (blanks (2*k)) := by
  have h := (original (blanks k)).done
  rw [blank_children,show (blanks k).length=k by simp [blanks]] at h
  exact h

theorem grows (k m : Nat) :
    runSource (source (blanks k)) (3*k*(2^m-1))=source (blanks (k*2^m)) := by
  induction m with
  | zero => simp [runSource,iterateSource]
  | succ m ih =>
    have eq : 2^(m+1)-1=(2^m-1)+2^m := by
      have := Nat.two_pow_pos m
      rw [Nat.pow_succ];omega
    rw [eq,Nat.mul_add,advance,ih,Nat.mul_assoc,doubled,Nat.pow_succ,
      ←Nat.mul_assoc k (2^m) 2, Nat.mul_comm (k*2^m) 2]

theorem infinite_silence (n k : Nat) (pos : 0<k) :
    (∀ m : Nat, ∃ t, m<(runSource (source (blanks k)) t).tape.length) ∧
    (∀ t, ¬matchAt ((machine n).row (blocks (blanks k))) t) := by
  constructor
  · intro m
    refine ⟨3*k*(2^m-1),?_⟩
    rw [grows]
    change m<(blocks (blanks (k*2^m))).length
    rw [block_length,blanks,List.length_replicate]
    have := Nat.le_mul_of_pos_left (2^m) pos
    have := Nat.lt_two_pow_self (n:=m)
    omega
  intro t hit
  have h := (exact_halt n _).mp ⟨t,hit⟩
  obtain ⟨s,mark⟩ := h
  have no (m t : Nat) (p : 0<m) :
      ¬target.marked (runSource (source (blanks m)) t) := by
    induction t using Nat.strongRecOn generalizing m with
    | ind t ih =>
      by_cases lo : t<3*m
      · exact (original _).quiet t (by simp [blanks,lo])
      rw [show t=3*m+(t-3*m) by omega,advance,doubled]
      exact ih (t-3*m) (by omega) (2*m) (by omega)
  exact no k s pos mark

end Rule30.ForwardLoom.Latch.Cyclic
