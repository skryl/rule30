import Rule30.TwoSixLogSend

/-!
Each record starts with q+1 occurrences of 6, followed by one or
more ordinary digits. The most recent record can be read without
its address or a count of previous instructions.
-/
namespace Rule30.Two.Six.Log
open Ray (Label Table)
open Ray.Field (Board)
open Finite (Record)

abbrev Entry (m : Nat) := Record (Label m)
def labels {m : Nat} (q : Label m) := List.replicate (q.val+1) 6
def raw {m : Nat} (z : Entry m) := labels z.1 ++ z.2
def valid {m : Nat} (z : Entry m) := 0<z.2.length ∧ Allowed z.2

def take (a : Nat × List Nat) (d : Nat) :=
  if d=6 then (if a.2=[] then a.1+1 else 0,[])
  else (a.1,a.2++[d])

def parse (w : List Nat) := w.foldl take (0,[0])
def closed (w : List Nat) := (parse w).2≠[]

def record (m : Nat) (w : List Nat) : Entry m :=
  let a := parse w
  (⟨a.1%(m+1),Nat.mod_lt _ (by omega)⟩,a.2)

def current (s : Board) (o m : Nat) := record m (payload s o)

variable {m o : Nat} {w : List Nat} {z : Entry m} {p : Table m} {s : Board}

theorem label_legal (q : Label m) : legal (labels q) := by
  intro d b
  have e := List.eq_of_mem_replicate b
  rw [e];decide

theorem digits_legal {xs : List Nat} (g : Allowed xs) : legal xs := by
  intro d b
  obtain ⟨j,h,rfl⟩ := List.getElem_of_mem b
  have u := g j
  rw [data,List.getElem?_eq_getElem h,Option.getD_some] at u
  omega

theorem valid.raw (h : valid z) : legal (Log.raw z) :=
  legal_both.mpr ⟨label_legal _,digits_legal h.2⟩

theorem valid.initial (c : Ray.State m) : valid (Finite.initial c) :=
  ⟨by rw [Finite.initial];simp only [width];omega,digits (Six.initial _ _)⟩

theorem valid.step (h : valid z) (p : Table m) : valid (Finite.step p z) :=
  ⟨by simp only [Finite.step,Six.length];omega,safe _ h.2⟩

theorem nonempty (z : Entry m) : 0<(raw z).length := by
  simp only [raw,labels,List.length_append,List.length_replicate];omega

private theorem markers (q j : Nat) :
    (List.replicate q 6).foldl take (j,[])=(j+q,[]) := by
  induction q generalizing j with
  | zero => simp
  | succ q ih =>
    rw [List.replicate_succ,List.foldl_cons,take]
    simp only [if_true,ih];congr 1;omega

private theorem digits_read {xs : List Nat} (g : Allowed xs) (q : Nat) (a : List Nat) :
    xs.foldl take (q,a)=(q,a++xs) := by
  induction xs generalizing a with
  | nil => simp
  | cons d xs ih =>
    have b : d<6 := g 0
    have u : Allowed xs := fun i => g (i+1)
    rw [List.foldl_cons,take,if_neg (by omega),ih u,List.append_assoc,List.singleton_append]

theorem closed.empty : closed [] := by unfold closed;decide

theorem closed.append (h : closed w) (g : valid z) :
    parse (w++raw z)=(z.1.val,z.2) := by
  rw [parse,raw,List.foldl_append,List.foldl_append,labels,List.replicate_succ,List.foldl_cons,take]
  change (z.2.foldl take ((List.replicate z.1.val 6).foldl take
    (if (6:Nat)=6 then (if (parse w).2=[] then (parse w).1+1 else 0,[])
    else ((parse w).1,(parse w).2++[6]))))=_
  rw [if_pos rfl,if_neg h,markers,Nat.zero_add,digits_read g.2,List.nil_append]

theorem closed.more (h : closed w) (g : valid z) : closed (w++raw z) := by
  rw [closed,h.append g]
  exact List.ne_nil_of_length_pos g.1

theorem recovered (h : closed w) (g : valid z) :
    record m (w++raw z)=z := by
  simp only [record,h.append g,Nat.mod_eq_of_lt z.1.isLt]

structure Ready (s : Board) (o : Nat) (z : Entry m) : Prop where
  ok : valid z
  old : ∃ w, closed w ∧ Holds s o (w++raw z)

theorem Ready.read (a : Ready s o z) : current s o m=z := by
  obtain ⟨w,h,g⟩ := a.old
  rw [current,g.read,recovered h a.ok]

end Rule30.Two.Six.Log
