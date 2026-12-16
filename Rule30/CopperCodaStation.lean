import Rule30.CopperCodaBoard

/-! A program with a rotating suffix supports station returns and every moving command. The program, the original tape and the stationary entries are loaded once. -/
namespace Rule30.Copper.Coda
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)


set_option Elab.async false
open Carillon (pair result translated mark store hit listen date)
open Carillon.Token

abbrev Schedule := Nat → Token → Token

def runAt (s : Schedule) : Nat → Token
  | 0 => clear
  | j+1 => s j (runAt s j)

def program (s : Schedule) : Program := fun j => result (s j)
def start (s : Schedule) (e : Row) := install (program s) Carillon.initial e

theorem right (s : Schedule) (e : Row) {i : Int} (h : 2<i) : start s e i=e i := by
  rw [start,install,assign,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem walk (s : Schedule) (j : Nat) :
    Carillon.initial.history (program s) 0 j=datum (pair (runAt s j)) := by
  induction j with
  | zero => rfl
  | succ i ih => rw [Register.history,Nat.zero_add,ih,program,translated,runAt]

theorem arrived (s : Schedule) (e : Row) (j : Nat) :
    Station (run (start s e) (period*j)) (program s) j (datum (pair (runAt s j))) := by
  have a := (install.station (program s) Carillon.initial e).each j
  rw [walk,Nat.zero_add] at a
  exact a

theorem lampAt (s : Schedule) (e : Row) (t : Nat) :
    watch (start s e) t ↔ ∃k,t=moment k ∧ runAt s (k+1)=hot := by
  rw [start,(install.station _ _ _).sounded]
  simp only [walk,mark]

structure Wheel where
  s : Schedule
  n : Nat
  b : Nat
  pos : 0<b
  cyclic : ∀j,n≤j → s (j+b)=s j
  shift : ∀i,runAt s (n+b*(i+1))=spin (runAt s (n+b*i))

namespace Wheel
variable (q : Wheel)

theorem closed : Cyclic (program q.s) q.n q.b := by
  exact ⟨q.pos,fun j h => by rw [program,program,q.cyclic j h]⟩

theorem drifts (e : Row) : Drift (start q.s e) (period*q.n) (period*q.b) := by
  apply rotating q.closed (fun i => runAt q.s (q.n+q.b*i))
  · intro i
    have h := arrived q.s e (q.n+q.b*i)
    rw [Nat.mul_add,←Nat.mul_assoc] at h
    exact h
  intro i
  rw [q.shift,rolled]

def installOn (p : CTS.Program) (w : Word) : Layout where
  p := p
  w := w
  row := start q.s (rail p w)
  delay := period*q.n
  block := period*q.b
  tail i h := right _ _ (by omega)
  rotation := q.drifts _

theorem west : ∃u r : Nat,0<r ∧ ∀p w,∀i≤(-1:Int)-u,
    (q.installOn p w).row (i-r)=(q.installOn p w).row i := by
  obtain ⟨u,r,h,g⟩ := q.closed.west
  exact ⟨u,r,h,fun p w => g _ _⟩

end Wheel

end Rule30.Copper.Coda
