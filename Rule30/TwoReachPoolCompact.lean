import Rule30.TwoReachPoolCount

/-!
A compatible prefix has at most two distinct table flags per label.
Remove repeated table queries, compress the unary tests to four bounds,
then add the unexamined terminal bit. Optional constant padding fixes
every compact clause at 2M+5 literals for M labels.
-/
namespace Rule30.Two.Reach.Pool
open Paths (Atom Path beginAt)
open Ray (Label Table State)
variable {m : Nat}

def isRecord : Atom m → Bool
  | .entry _ _ | .terminal _ => true
  | _ => false

def records : List (Atom m) → List (Atom m)
  | [] => []
  | a::u => if isRecord a && decide (a∉u) then a::records u else records u

theorem record_mem (a : Atom m) (u : List (Atom m)) :
    a∈records u ↔ a∈u ∧ isRecord a=true := by
  induction u with
  | nil => simp [records]
  | cons b u ih =>
    by_cases e : a=b
    · subst b
      by_cases v : a∈u <;> cases w : isRecord a <;> simp [records,v,w,ih]
    rw [records]
    split <;> simp [e,ih]

theorem record_distinct (u : List (Atom m)) : (records u).Nodup := by
  induction u with
  | nil => simp [records]
  | cons a u ih =>
    rw [records]
    split
    next h =>
      rw [Bool.and_eq_true,decide_eq_true_eq] at h
      exact List.nodup_cons.mpr ⟨fun e => h.2 ((record_mem a u).mp e).1,ih⟩
    exact ih

theorem record_ok (p : Table m) (x y : Nat) (u : List (Atom m)) :
    (records u).all (Paths.read p x y)=u.all (tableOnly p) := by
  rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  constructor
  · intro h a e
    by_cases b : isRecord a=true
    · have z := h a ((record_mem a u).mpr ⟨e,b⟩)
      cases a <;> simp_all [isRecord,Paths.read,tableOnly]
    cases a <;> simp_all [isRecord,tableOnly]
  intro h a e
  obtain ⟨l,b⟩ := (record_mem a u).mp e
  have z := h a l
  cases a <;> simp_all [isRecord,Paths.read,tableOnly]

private def keys (q : Label m) : Instr (Label m) → List (Atom m)
  | .incX r => [.entry q (.incX,r),.one]
  | .incY r => [.entry q (.incY,r),.one]
  | .decX r z => [.entry q (.decX,r),.entry q (.zeroX,z)]
  | .decY r z => [.entry q (.decY,r),.entry q (.zeroY,z)]
  | .halt => [.entry q (.wait,q),.terminal q]

private theorem keys_len (p : Table m) (u : List (Label m)) :
    (u.flatMap (fun q => keys q (p q))).length=2*u.length := by
  induction u with
  | nil => simp
  | cons q u ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    have l : (keys q (p q)).length=2 := by cases p q <;> rfl
    omega

private theorem key_mem (p : Table m) (a : Atom m) (g : isRecord a=true)
    (h : tableOnly p a=true) : ∃ q, a∈keys q (p q) := by
  cases a with
  | entry q e =>
    refine ⟨q,?_⟩
    rcases e with ⟨d,r⟩
    rw [tableOnly,Paths.lookup] at h
    cases e : p q <;> cases d <;> simp [keys,e] at h ⊢ <;> exact h
  | terminal q =>
    refine ⟨q,?_⟩
    rw [tableOnly,decide_eq_true_eq] at h
    simp [h,keys]
  | _ => contradiction

theorem record_bound {u : List (Atom m)} {p : Table m} (g : u.all (tableOnly p)=true) :
    (records u).length≤2*(m+1) := by
  have l := keys_len p (Paths.labels m)
  rw [Paths.labels,List.length_ofFn] at l
  rw [← l]
  apply length_le (record_distinct _)
  intro a e
  obtain ⟨v,f⟩ := (record_mem a u).mp e
  obtain ⟨q,z⟩ := key_mem p a f (List.all_eq_true.mp g a v)
  exact List.mem_flatMap.mpr ⟨q,label_mem q,z⟩

def compact (u : List (Atom m)) :=
  records u ++ List.replicate (2*(m+1)-(records u).length) .one ++ bounds true u ++ bounds false u

theorem compact_ok (p : Table m) (x y : Nat) (u : List (Atom m)) :
    (compact u).all (Paths.read p x y)=u.all (Paths.read p x y) := by
  have v (k : Nat) : (List.replicate k .one).all (Paths.read p x y)=true := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.all_cons,ih];rfl
  simp only [compact,List.all_append,record_ok,v,Bool.and_true,bounds_ok,
    if_pos rfl,Bool.false_eq_true,if_false]
  exact (split_tests _ _ _ _).symm

def clause (shorten : Bool) (q : Label m) (w : Path m) :=
  if shorten then compact (tests (beginAt q) w) ++ [.terminal (last (beginAt q) w)]
  else Paths.draft (beginAt q) w

def width (shorten : Bool) (m h : Nat) := if shorten then 2*(m+1)+5 else 2*h+1

theorem clause_ok (shorten : Bool) (p : Table m) (s : State m) (w : Path m) :
    (clause shorten s.pc w).all (Paths.read p s.x s.y)=Paths.valid p s w := by
  cases shorten
  · rfl
  rw [clause,if_pos rfl,Paths.valid,Paths.check,draft,List.all_append,compact_ok,List.all_append]

theorem clause_size (shorten : Bool) {q : Label m} {h : Nat} {w : Path m}
    (e : w ∈ pool q h) : (clause shorten q w).length=width shorten m h := by
  obtain ⟨l,g⟩ := sound e
  cases shorten
  · rw [clause,if_neg (by decide),Paths.width,l];rfl
  obtain ⟨p,x,y,u⟩ := (feasible_iff _ _).mp g
  rw [split_tests,Bool.and_eq_true,Bool.and_eq_true] at u
  have v := record_bound u.1.1
  simp only [clause,if_pos rfl,if_true,compact,List.length_append,List.length_replicate,
    bounds,List.length_cons,List.length_nil,width]
  omega

end Rule30.Two.Reach.Pool
