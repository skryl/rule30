import Rule30.GridRevisitMajorityHigherShiftWordRoute
import Rule30.TransitWakeCounter

/-!
Deposit a live two-cell answer into any protected address of the
period-28 register. A single final pair can correct for the known
travel phase. The remaining western stream is independent of the
answer. The whole original western background is recovered.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store
open Transit.Wake
open Carrier (ray Agree background)
open Arithmetic (Tape)
open Diagonal.Packets (readAt read_equal)
open Word (Line)
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option Elab.async false

def offset (n i : Nat) (v : Tape) (u : Nat) := choose seed (n+u+1+7) i v
def pattern (n i : Nat) (v : Tape) (u : Nat) :=
  ray seed (n+1+7+4*offset n i v u)
def correction (n i : Nat) (v : Tape) (u : Nat) :=
  pattern n i v u (site i) ^^ target (n+u+1) i v (site i)
def headPair (d : Bool) (f : Diagonal.Tape) : Diagonal.Tape
  | 0 => (d,d)
  | t+1 => f t
def rest (n i : Nat) (v : Tape) (u : Nat) := readAt (pattern n i v u) (site i-2)
def stock (n i : Nat) (v : Tape) (u : Nat) := headPair (correction n i v u) (rest n i v u)
structure Stored (x : Row) (n i : Nat) (v : Tape) (u : Nat) (b : Bool) : Prop where
  earlier : Agree (site i-1) (ray x n) (pattern n i v u)
  value : ray x n (site i)=(correction n i v u ^^ b)

variable {x : Row} {n i t u : Nat} {v : Tape} {b : Bool}

theorem positive (i : Nat) : 1≤site i := by
  have h := seed.mark.low i
  unfold site;omega

theorem later (n i : Nat) (v : Tape) (u : Nat) :
    ray (pattern n i v u) u=target (n+u+1) i v := by
  rw [pattern,←Carrier.add,show n+1+7+4*offset n i v u+u=n+u+1+7+4*offset n i v u by omega]
  rfl

theorem protectedAt (n i : Nat) (v : Tape) (u : Nat) :
    Rail (pattern n i v u) (clock i) (site i) := by
  have h : wait (clock i)≤offset n i v u :=
    Transit.Wake.late _ _ _
  exact seed.mark.late _ _ (by omega)

theorem close (h : Line (run x n) (site i-1-↑n) (false,correction n i v u ^^ b) (rest n i v u)) :
    Stored x n i v u b := by
  have a := h.pair
  rw [Prod.mk.injEq] at a
  constructor
  · intro j l
    change run x n (j-↑n)=pattern n i v u j
    by_cases d : j=site i-1
    · rw [d,a.1]
      simpa only [Transit.Wake.start] using ((protectedAt n i v u).guard 0).symm
    have e := read_equal h.supply (j-↑n) (by omega)
    rw [show j-↑n-(site i-1-↑n-1)+(site i-2)=j by omega] at e
    exact e
  rw [ray,show site i-↑n=site i-1-↑n+1 by omega]
  exact a.2

theorem put (h : Line (run x t) (site i-1-↑t) (false,b) (stock (t+1) i v u)) :
    Stored x (t+1) i v u b := by
  have e := h.next
  have q (a b : Bool) : Diagonal.send (a,a) (false,b)=(false,a ^^ b) := by
    cases a <;> cases b <;> rfl
  rw [stock,headPair,q,show site i-1-↑t-1=site i-1-↑(t+1:Nat) by omega] at e
  exact close e

theorem Stored.deliver (h : Stored x n i v u b) :
    Written (ray x (n+u)) (n+u+1) i v b := by
  rw [Carrier.add]
  constructor
  · rw [←later]
    exact h.earlier.after u
  have d := (protectedAt n i v u).delta h.earlier u
  rw [h.value,correction,later] at d
  exact (by decide : ∀a b c d : Bool,(a ^^ c)=((d ^^ c ^^ b) ^^ d) → a=b) _ _ _ _ d

theorem rewind {g : Nat} (h : Commands.Tail (ray x t) g t) :
    Commands.Tail x (g+t) 0 := by
  induction t generalizing g with
  | zero => rw [Transit.Wake.start] at h; exact h
  | succ t ih =>
    rw [Carrier.add] at h
    rw [show g+(t+1)=g+1+t by omega]
    exact ih (Commands.restore h)

theorem Stored.background (h : Stored x n i v u b) : Commands.Tail x n 0 := by
  have q := (seed.mark.after (n+1+7+4*offset n i v u)).left
  rw [Nat.zero_add,cycle,show n+1+7=n+4*2 by omega,cycle] at q
  have a := positive i
  have d : Commands.Tail (ray x n) 0 n := by
    intro j _
    exact (h.earlier _ (by omega)).trans (q _ (by omega))
  simpa only [Nat.zero_add] using rewind d

theorem Stored.register (h : Stored x n i v u b) (q : Nat) :
    Arithmetic.Agree (i+1) (data (ray x (n+u)) q)
      (Arithmetic.iterate (update4 (n+u+1)) q (loadedWord v i b)) :=
  h.deliver.compute q

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store
