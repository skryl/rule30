import Rule30.HiddenTileHollySixteenTenTagStreamAlarm
import Rule30.HiddenTileHollySixteenTenTagCycle

/-! Every nonempty finite script gives a cyclic tag program and
one common pair of periodic exteriors for all ten input tapes. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Bank.Stream
open Routing.Op (LeftEq)
open Ivy.Fifo (line)
open Count (found)
open Fir (view)

structure Script where
  size : Nat
  positive : 0<size
  code : Fin size → Op

def play (s : Script) (n : Nat) := s.code ⟨n%s.size,Nat.mod_lt _ s.positive⟩
def source (s : Script) : CTS.Program :=
  ⟨3*s.size,by have := s.positive;omega,fun j => instruction (play s) j.val⟩

variable {x y : Row} {i a : State} {f : Feed} {m : Nat}

theorem play.periodic (s : Script) (n : Nat) : play s (n+s.size)=play s n := by
  rw [play,play]
  congr 1
  exact Fin.ext (Nat.add_mod_right _ _)

theorem commandCycle (h : ∀n,f (n+m)=f n) (k : Nat) : cmd f (k+3*m)=cmd f k := by
  rw [cmd,cmd,show (k+3*m)/3=k/3+m by omega,h]

theorem ruleCycle (s : Script) (k : Nat) :
    instruction (play s) (k+3*s.size)=instruction (play s) k := by
  rw [instruction,instruction,commandCycle (play.periodic s),show (k+3*s.size)%3=k%3 by omega]

theorem agrees (s : Script) (k : Nat) :
    Ivy.Fifo.table (source s) k=instruction (play s) k := by
  change instruction (play s) (k%(3*s.size))=instruction (play s) k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases a : k<3*s.size
    · rw [Nat.mod_eq_of_lt a]
    have p := s.positive
    have e : instruction (play s) ((k-3*s.size)%(3*s.size))=
        instruction (play s) (k-3*s.size) := ih _ (by omega)
    rw [show k=k-3*s.size+3*s.size by omega,Nat.add_mod_right,e,ruleCycle]

theorem supplyCycle (h : ∀n,f (n+m)=f n) (k : Nat) : supply f (k+3*m)=supply f k := by
  have v (n : Nat) : visits f (k+3*m) n=visits f k n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      rw [visits,visits,show k+3*m+1=k+1+3*m by omega,ih,turn,turn,
        commandCycle h,show (k+3*m)%3=k%3 by omega]
  funext j
  rw [supply,supply,v]

theorem recurring (h : ∀n,f (n+m)=f n) (d : 0<m) :
    ∃a p,∃l : 0<p,a+p≤limit (period*(3*m)) (period*(3*m)) ∧
      ∀i : State,Present ((install (supply f 0) (key ∘ Tag.label) a p l).row (tape i)) (supply f 0) i := by
  let t := period*(3*m)
  have g := running (loaded (supply f 0) 0) (3*m)
  have c : supply f (3*m)=supply f 0 := by simpa using supplyCycle h 0
  rw [c] at g
  have z : LeftEq (view (run (place (supply f 0) (key 0)) t) (↑t-↑t)) (supply f 0) := by
    rw [Int.sub_self]
    intro j l
    rw [view,Int.zero_add]
    exact g.base _ l
  obtain ⟨a,p,l,u,e⟩ := repeating (by unfold t period;omega) (by omega) z
  refine ⟨a,p,l,u,fun i => ?_⟩
  have b := installedPatch (key ∘ Tag.label) l e (tape i)
  rw [Function.comp_apply,Tag.identifies] at b
  exact b

theorem traceAgrees (g : Present x (supply f 0) i) (p : CTS.Program)
    (h : ∀k,Ivy.Fifo.table p k=instruction f k) (k : Nat) :
    run x (monitor k) sensor=false ↔ line p (tape i) k=[] := by
  rw [alarm g,simulates p h]

theorem onExteriors (s : Script) : ∃e : Encoding,∀i : State,
    Present (e.row (tape i)) (supply (play s) 0) i ∧
    ((∃t,found (e.row (tape i)) t) ↔ ∃k,line (source s) (tape i) k=[]) := by
  obtain ⟨a,p,l,_,g⟩ := recurring (play.periodic s) s.positive
  refine ⟨install (supply (play s) 0) (key ∘ Tag.label) a p l,fun i => ⟨g i,?_⟩⟩
  simp only [appears (g i),simulates (source s) (agrees s)]

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Bank.Stream
