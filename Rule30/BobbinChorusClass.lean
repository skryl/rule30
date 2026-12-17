import Rule30.BobbinChorusPartition

/-! One detector word and one single-tick sampling phase work for arbitrarily large banks of real pending highs. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Chorus
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (pin due point physical)
open Echo (actual carrier site tick)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

def rank (i k : Nat) := i+1+k
def depth (i k : Nat) := lag (rank i k)
def limit (i : Nat) := (Pin.tape i).length
def delay (i : Nat) := tick (i+limit i) + depth i (limit i)
def leader (i : Nat) := Seam.High (Pin.input true true) i 4
def pending (i k : Nat) := 14≤i ∧ 2≤k ∧ (Pin.tape i)[k]?=some true ∧ leader i
def table (i k : Nat) (q : Fin 256) := Parity.gate (carrier (delay i)) (tick i+q.val) (rank i k)
def active (c : Fin 13) (q : Fin 256) (i k : Nat) :=
  pending i k ∧ phase (depth i k)=c ∧ RawCounter.mixed (rank i k) (table i k q)=true

theorem plenty : Rich pending := by
  have h : Rich (fun i k => (k=0 ∨ k=1) ∨ pending i k) := by
    intro m
    let i := Seam.spine (Pin.input true true) 14 (m+12)
    obtain ⟨g,u,v⟩ := Seam.march Pin.ancestor (m+12)
    have h : m+14≤i := by unfold i;omega
    have z : Pin.Many (Pin.tape i) m := by
      apply Pin.locations (Fifo.phase i)
      change m+12≤(read (Pin.input true true) i).ones.length
      unfold i
      omega
    obtain ⟨f,r,s⟩ := z
    refine ⟨i,by omega,List.ofFn f,?_,by simp,?_⟩
    · apply List.pairwise_iff_getElem.mpr
      intro a b u v e
      rw [List.getElem_ofFn,List.getElem_ofFn]
      intro f
      exact (Nat.ne_of_lt e) (congrArg Fin.val (r _ _ f))
    intro k v
    obtain ⟨z,rfl⟩ := List.mem_ofFn.mp v
    by_cases u : f z<2
    · exact Or.inl (by omega)
    exact Or.inr ⟨by omega,by omega,(s z).1,g⟩
  rcases either h with u|v
  · exact False.elim ((either u).elim (scarce 0) (scarce 1))
  exact v

theorem common :
    ∃ c q,Rich (active c q) := by
  obtain ⟨c,h⟩ := select (z:=13) (A:=fun i k c => pending i k ∧ phase (depth i k)=c)
    (plenty.map fun i k p => ⟨_,p,rfl⟩)
  refine ⟨c,select (z:=256) (A:=fun i k q => active c q i k) (h.map ?_)⟩
  intro i k p
  obtain ⟨q,l,g⟩ := Parity.single (carrier (delay i)) (tick i) (rank i k)
  exact ⟨⟨q,l⟩,p.1,p.2,g⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Chorus
