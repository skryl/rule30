import Rule30.HiddenTileHollySixteenTenTagQuadAlarm
import Rule30.HiddenTileHollySixteenTenTagRun

/-! Every nonempty finite script gives a cyclic tag program and
one common pair of periodic exteriors for all six input tapes. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Quad.Stream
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
  ⟨5*s.size,by have := s.positive;omega,fun j => instruction (play s) j.val⟩

variable {x y : Row} {i a : Active} {f : Feed} {m : Nat}

theorem play.periodic (s : Script) (n : Nat) : play s (n+s.size)=play s n := by
  rw [play,play]
  congr 1
  exact Fin.ext (Nat.add_mod_right _ _)

theorem commandCycle (h : ∀n,f (n+m)=f n) (k : Nat) : f ((k+5*m)/5)=f (k/5) := by
  rw [show (k+5*m)/5=k/5+m by omega,h]

theorem ruleCycle (s : Script) (k : Nat) :
    instruction (play s) (k+5*s.size)=instruction (play s) k := by
  rw [instruction,instruction,commandCycle (play.periodic s),show (k+5*s.size)%5=k%5 by omega]

theorem agrees (s : Script) (k : Nat) :
    Ivy.Fifo.table (source s) k=instruction (play s) k := by
  change instruction (play s) (k%(5*s.size))=instruction (play s) k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases a : k<5*s.size
    · rw [Nat.mod_eq_of_lt a]
    have p := s.positive
    have e : instruction (play s) ((k-5*s.size)%(5*s.size))=
        instruction (play s) (k-5*s.size) := ih _ (by omega)
    rw [show k=k-5*s.size+5*s.size by omega,Nat.add_mod_right,e,ruleCycle]

theorem supplyCycle (h : ∀n,f (n+m)=f n) (k : Nat) : supply f (k+5*m)=supply f k := by
  have v (n : Nat) : visits f (k+5*m) n=visits f k n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      rw [visits,visits,show k+5*m+1=k+1+5*m by omega,ih,turn,turn,receiver,receiver,
        commandCycle h,show (k+5*m)%5=k%5 by omega]
  funext j
  rw [supply,supply,v]

def label (w : List Bool) := record (((List.finRange 6).find? fun i => tape i == w).getD 0)

theorem identifies (r : Active) : label (tape r)=record r := by decide +revert +kernel

theorem recurring (h : ∀n,f (n+m)=f n) (d : 0<m) :
    ∃a p,∃l : 0<p,a+p≤limit (period*(5*m)) (period*(5*m)) ∧
      ∀i : Active,Present ((install (supply f 0) (key ∘ label) a p l).row (tape i)) (supply f 0) (record i) := by
  let t := period*(5*m)
  have g := running (loaded (supply f 0) (record 0)) (5*m)
  have c : supply f (5*m)=supply f 0 := by simpa using supplyCycle h 0
  rw [c] at g
  have z : LeftEq (view (run (place (supply f 0) (key 0)) t) (↑t-↑t)) (supply f 0) := by
    rw [Int.sub_self]
    intro j l
    rw [view,Int.zero_add]
    exact g.base _ l
  obtain ⟨a,p,l,u,e⟩ := repeating (by unfold t period;omega) (by omega) z
  refine ⟨a,p,l,u,fun i => ?_⟩
  have b := installedPatch (key ∘ label) l e (tape i)
  rw [Function.comp_apply,identifies] at b
  exact b

theorem traceAgrees (g : Present x (supply f 0) (record i)) (p : CTS.Program)
    (h : ∀k,Ivy.Fifo.table p k=instruction f k) (k : Nat) :
    run x (monitor k) sensor=false ↔ line p (tape i) k=[] := by
  rw [alarm g,simulates p h]

theorem onExteriors (s : Script) : ∃e : Encoding,∀i : Active,
    Present (e.row (tape i)) (supply (play s) 0) (record i) ∧
    ((∃t,found (e.row (tape i)) t) ↔ ∃k,line (source s) (tape i) k=[]) := by
  obtain ⟨a,p,l,_,g⟩ := recurring (play.periodic s) s.positive
  refine ⟨install (supply (play s) 0) (key ∘ label) a p l,fun i => ⟨g i,?_⟩⟩
  simp only [appears (g i),simulates (source s) (agrees s)]

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Quad.Stream
