import Rule30.ForwardLoomGenerated
import Rule30.ForwardLoomPorts

/-!
Two independent source letters per sender. They control different
cyclic tag appends. The mark comes from a newly appended symbol.
The unmarked family can keep growing forever.
-/
namespace Rule30.ForwardLoom.Corridor
open Latch.Cyclic (target entry State runSource blocks blanks Silent advance)
open CTS (next initial)

def chunk (a b : Bool) : Word := [a,false,false,b,true,false]

def brood (a b : Bool) : Word :=
  (if a then entry 0 else []) ++ (if b then entry 0 else []) ++ entry 1

def payload : Word → Word
  | [] => []
  | [a] => chunk a false
  | a::b::w => chunk a b ++ payload w

def children : Word → Word
  | [] => []
  | [a] => brood a false
  | a::b::w => brood a b ++ children w

def source (w : Word) : State := initial target.prog (payload w)

def marks (w : Word) (i : Nat) := target.marked (runSource (source w) i)

def command (m k : Nat) := 6*(m+k)+2

theorem width (w : Word) : (payload w).length=6*count w := by
  induction w using payload.induct with
  | case1 => rfl
  | case2 => simp [payload,count,chunk]
  | case3 a b w ih =>
    rw [payload,List.length_append,ih,show (chunk a b).length=6 by rfl]
    simp only [count,List.length_cons]
    omega

theorem triple (a b : Bool) (v : Word) :
    Silent (initial target.prog (a::b::false::v))
      (initial target.prog (v++(if a then entry 0 else [])++(if b then entry 1 else []))) 3 := by
  constructor
  · cases a <;> cases b <;> simp [runSource,iterateSource,next,initial,target,entry]
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · intro h; exact (by decide : (0:Fin 3)≠2) h.1
  · intro h; exact (by decide : (1:Fin 3)≠2) h.1
  intro h
  cases a <;> cases b <;> exact (by decide : (some false:Option Bool)≠some true) h.2

theorem six (a b : Bool) (v : Word) :
    Silent (initial target.prog (chunk a b++v)) (initial target.prog (v++brood a b)) 6 := by
  have e := triple a false (b::true::false::v)
  simp only [Bool.false_eq_true,if_false,List.append_nil,List.cons_append] at e
  have q := e.join (triple b true _)
  simpa [chunk,brood,List.append_assoc] using q

theorem full (w v : Word) :
    Silent (initial target.prog (payload w++v))
      (initial target.prog (v++children w)) (6*count w) := by
  induction w using payload.induct generalizing v with
  | case1 =>
    rw [children,List.append_nil]
    exact ⟨rfl,fun i hi => by change i<0 at hi;omega⟩
  | case2 a => simpa [payload,children,count] using six a false v
  | case3 a b w ih =>
    have q := six a b (payload w++v)
    rw [List.append_assoc] at q
    have e := q.join (ih (v++brood a b))
    rw [List.append_assoc] at e
    rw [payload,List.append_assoc,children,
      show 6*count (a::b::w)=6+6*count w by simp only [count,List.length_cons];omega]
    exact e

theorem whole (w : Word) :
    Silent (source w) (initial target.prog (children w)) (6*count w) := by
  simpa [source] using full w []

structure Charge (w : Word) (k : Nat) : Prop where
  within : k<count w
  earlier : ∀ j<2*k, bit w j=false
  active : (bit w (2*k) || bit w (2*k+1))=true
  first : ∃ v, children w=blocks (blanks (2*k))++(entry 0++v)

structure Empty (w : Word) : Prop where
  low : ∀ j, bit w j=false
  doubled : children w=blocks (blanks (2*count w))

private theorem grow (k : Nat) :
    blocks (blanks (2*(k+1)))=brood false false++blocks (blanks (2*k)) := by
  rw [show blanks (2*(k+1))=false::false::blanks (2*k) by
        simp [blanks,Nat.mul_succ,List.replicate_succ]]
  rfl

private theorem shift (w : Word) (j : Nat) :
    bit (false::false::w) (j+2)=bit w j := by
  simp [bit]

theorem split (w : Word) : Empty w ∨ ∃ k, Charge w k := by
  induction w using payload.induct with
  | case1 => exact .inl ⟨fun i => by simp [bit],rfl⟩
  | case2 a =>
    cases a
    · left
      refine ⟨?_,rfl⟩
      intro j
      cases j <;> simp [bit]
    right
    exact ⟨0,by decide,fun j h => by omega,rfl,entry 1,rfl⟩
  | case3 a b w ih =>
    by_cases e : (a || b)=true
    · right
      refine ⟨0,by simp only [count,List.length_cons];omega,fun j h => by omega,e,?_⟩
      rw [children]
      cases a <;> cases b
      · contradiction
      · exact ⟨entry 1++children w,rfl⟩
      · exact ⟨entry 1++children w,rfl⟩
      exact ⟨entry 0++entry 1++children w,rfl⟩
    have : a=false ∧ b=false := by cases a <;> cases b <;> simp_all
    rcases this with ⟨rfl,rfl⟩
    have eq : count (false::false::w)=count w+1 := by simp only [count,List.length_cons];omega
    rcases ih with g|⟨k,g⟩
    · left
      refine ⟨?_,by rw [children,g.doubled,eq,grow]⟩
      intro j
      rcases j with _|_|j
      · rfl
      · rfl
      exact (shift w j).trans (g.low j)
    right
    refine ⟨k+1,by rw [eq];exact Nat.succ_lt_succ g.within,?_,?_,?_⟩
    · intro j hj
      rcases j with _|_|j
      · rfl
      · rfl
      exact (shift w j).trans (g.earlier j (by omega))
    · rw [Nat.mul_succ,shift,show 2*k+2+1=2*k+1+2 by omega,shift]
      exact g.active
    obtain ⟨v,hv⟩ := g.first
    exact ⟨v,by rw [children,hv,grow,List.append_assoc]⟩

variable {w : Word} {k : Nat}

theorem Charge.generated (h : Charge w k) : First (marks w) (command (count w) k) := by
  obtain ⟨v,hv⟩ := h.first
  have z := whole w
  rw [hv] at z
  have y := Latch.Cyclic.pass (blanks (2*k)) (entry 0++v)
  rw [show 3*(blanks (2*k)).length=6*k by simp [blanks];omega,List.append_assoc] at y
  have q := (z.join y).join (Latch.Cyclic.finale _)
  rw [command,Nat.mul_add]
  refine ⟨?_,q.quiet⟩
  rw [marks,q.done]
  exact ⟨rfl,rfl⟩

theorem Charge.alarm (h : Charge w k) : Both (machine.row w) (date (count w) k) :=
  (wire w k h.within h.earlier).alarm h.active

theorem Empty.never (h : Empty w) (i : Nat) : ¬marks w i := by
  have e := whole w
  by_cases ht : i<6*count w
  · exact e.quiet i ht
  rw [marks,show i=6*count w+(i-6*count w) by omega,advance,e.done,h.doubled]
  have no (m t : Nat) :
      ¬target.marked (runSource (Latch.Cyclic.source (blanks m)) t) := by
    induction t using Nat.strongRecOn generalizing m with
    | ind t ih =>
      by_cases zero : m=0
      · subst m
        have eq : runSource (Latch.Cyclic.source (blanks 0)) t=Latch.Cyclic.source (blanks 0) := by
          clear ih
          induction t with
          | zero => rfl
          | succ t hh => exact hh
        rw [eq]
        exact fun a => (by decide : (0:Fin 3)≠2) a.1
      by_cases lo : t<3*m
      · exact (Latch.Cyclic.original _).quiet t (by simp [blanks,lo])
      rw [show t=3*m+(t-3*m) by omega,advance,Latch.Cyclic.doubled]
      exact ih (t-3*m) (by omega) (2*m)
  exact no _ _

theorem Empty.unbounded (h : Empty w) (pos : 0<count w) :
    ∀ m : Nat, ∃ t, m<(runSource (source w) t).tape.length := by
  intro m
  obtain ⟨t,ht⟩ := (Latch.Cyclic.infinite_silence 0 (2*count w) (by omega)).1 m
  refine ⟨6*count w+t,?_⟩
  rw [advance,(whole w).done,h.doubled]
  exact ht

end Rule30.ForwardLoom.Corridor
