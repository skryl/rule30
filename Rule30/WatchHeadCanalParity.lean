import Rule30.WatchHeadCanalRounds

/-! A four-phase cyclic table. Original bits choose three or four
nonempty appends per pair of four-letter blocks and the final
append. In the next generation, the phase of a final one selects
the appendant that writes the answer. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Parity
open Compass.Pulse (Word)

def prog : CTS.Program :=
  ⟨4,by decide,fun i => match i.val with
    | 0 => [] | 1 => [false] | 2 => [false,false] | _ => [true]⟩

def goal : Plan.Target :=
  ⟨prog,⟨0,by decide⟩,2,by decide,by
    intro i
    have h : i.val<4 := i.isLt
    change (match i.val with
      | 0 => [] | 1 => [false] | 2 => [false,false] | _ => [true]).length≤2
    split <;> decide⟩

def parity : Word → Bool
  | [] => false
  | b::v => b ^^ parity v

def group (a b : Bool) : Word := [false,true,a,b]

def tape : Word → Word
  | [] => group false true
  | a::w => group a false++group true false++tape w

def zeros : Word → Nat
  | [] => 1
  | a::w => (4+2*a.toNat)+zeros w

def writes : Word → Nat
  | [] => 2
  | a::w => (3+a.toNat)+writes w

def config (k : Nat) (w : Word) : CTS.Config prog :=
  ⟨⟨k%4,by change k%4<4;omega⟩,w⟩

def initial := CTS.initial prog

def tally (c : CTS.Config prog) : Nat → Nat
  | 0 => 0
  | i+1 => (if c.tape.head?=some true ∧ prog.rules c.phase≠[] then 1 else 0)+
      tally (CTS.next c) i

def Span (c : CTS.Config prog) (k : Nat) (d : CTS.Config prog) (m : Nat) :=
  iterateSource CTS.next c k=d ∧
  (∀ i<k, ¬goal.marked (iterateSource CTS.next c i)) ∧
  tally c k=m

theorem join {x y z : CTS.Config prog} {a b u v : Nat}
    (h : Span x a y u) (e : Span y b z v) : Span x (a+b) z (u+v) := by
  refine ⟨by rw [Scan.add,h.1,e.1],?_,?_⟩
  · intro i l
    by_cases c : i<a
    · exact h.2.1 _ c
    rw [show i=a+(i-a) by omega,Scan.add,h.1]
    exact e.2.1 _ (by omega)
  have t (w : CTS.Config prog) (r : Nat) :
      tally w (r+b)=tally w r+tally (iterateSource CTS.next w r) b := by
    induction r generalizing w with
    | zero => simp [tally,iterateSource]
    | succ r ih => rw [Nat.succ_add,tally,ih,tally,iterateSource,Nat.add_assoc]
  rw [t,h.1,h.2.2,e.2.2]

theorem width (w : Word) : (tape w).length=8*w.length+4 := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [tape,group,ih];omega

theorem many (w : Word) :
    3*w.length+2≤writes w ∧ 4*w.length+1≤zeros w ∧ zeros w%4=1+2*(parity w).toNat := by
  induction w with
  | nil => decide
  | cons a w ih =>
    rw [writes,zeros,parity,List.length_cons]
    cases a <;> cases h : parity w <;> rw [h] at ih <;> simp at * <;> omega

def out (a b : Bool) : Word :=
  [false] ++ (if a then [false,false] else []) ++ (if b then [true] else [])

theorem block (a b : Bool) (w : Word) :
    Span (initial (group a b++w)) 4 (initial (w++out a b)) (1+a.toNat+b.toNat) := by
  refine ⟨?_,?_,?_⟩
  · cases a <;> cases b <;> simp [group,out,iterateSource,initial,CTS.initial,CTS.next,prog] <;> decide
  · intro i h
    have k : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases k with rfl|rfl|rfl|rfl <;> cases a <;> cases b <;>
      simp [group,iterateSource,initial,CTS.initial,CTS.next,prog,goal,Plan.Target.marked]
  cases a <;> cases b <;> simp [group,tally,initial,CTS.initial,CTS.next,prog]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Parity
