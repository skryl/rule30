import Rule30.WatchHeadRenewSeed

/-!
At the first return the two parity bits can take arbitrary values
in the diagnostic run. The receiver then tests equality of exactly
the two amounts decoded from the edited row. The natural run uses
the pair computed by the upper port.
-/
namespace Rule30.HeadRenew.Input
open HeadBalances (amount)
open HeadCascade (equal nor Gate Written Meter)
open HeadCompare (writeX replace)

structure Ready (c : Input) (v : Row) (x y q : Bool) : Prop where
  port : Port v (c.source-1) x y q
  meter : Meter (step v) 0 c.u c.d c.k

variable (c : Input)

theorem ready : c.Ready (run c.seed 8) c.q c.q (!c.q) :=
  ⟨c.stored,c.armed⟩

def uVal (x : Bool) := 128*c.u+1+(!x).toNat
def dVal (y : Bool) := 128*c.d+2+y.toNat
def answer (p : Bool) := decide ((c.counts p).next.a=(c.counts p).next.b)

theorem test (x y : Bool) :
    equal c.u c.d x y=decide (c.uVal x=c.dVal y) := by
  rw [HeadCascade.test]
  cases x <;> cases y <;> by_cases h : c.u=c.d <;>
    simp [uVal,dVal,nor,h] <;> omega

theorem result (p : Bool) :
    equal c.u c.d p p=c.answer p ∧ c.answer p=(decide (c.u=c.d) && !p) := by
  have a : equal c.u c.d p p=c.answer p := c.test p p
  rw [←a,HeadCascade.test]
  by_cases h : c.u=c.d <;> simp [h,nor]

namespace Ready
variable {c : Input} {v : Row} {x y q : Bool}

theorem send (h : c.Ready v x y q) : step v c.source=nor x y := by
  have u := h.port.emit
  rwa [Int.sub_add_cancel] at u

theorem control (h : c.Ready v x y q) :
    Gate (run v (1+c.time)) (-17) c.k (equal c.u c.d x y) := by
  rw [run_add]
  exact h.meter.decision h.send

theorem first (h : c.Ready v x y q) :
    (∀ m<c.time-1, ∀ i, -1≤i → i≤1 → run (step v) m i=false) ∧
    run (step v) (c.time-1) (-1)=true ∧ run (step v) (c.time-1) 0=false ∧
    run (step v) (c.time-1) 1=equal c.u c.d x y := by
  simpa [time] using h.meter.detect h.send

theorem write (h : c.Ready v x y q) :
    let a := equal c.u c.d x y
    Written (run v (1+c.time+10)) (-7) (writeX c.k a) a := by
  rw [run_add]
  exact h.control.write

theorem edit (h : c.Ready v x y q) (a b : Bool) :
    c.Ready (replace v (c.source-1) a b) a b q := by
  refine ⟨h.port.store a b,h.meter.not_changed ?_⟩
  intro i hi
  change i<c.source at hi
  exact h.port.shield a b i (by omega)

theorem read (h : c.Ready v x y q) :
    unpack v (c.marker-40) (c.source+8)=(c.uVal x,c.dVal y,q) := by
  obtain ⟨⟨a,b,_⟩,z⟩ := h.port.read
  rw [unpack,show c.source+8-8=c.source-1+1 by omega,
    show c.source+8-7=c.source-1+2 by omega,
    show c.source+8-6=c.source-1+3 by omega,a,b,z]
  have r : (((c.source+8+10)*64-1024)/1024).toNat=128*c.u+1 := by
    simp [source,HeadCascade.right,HeadCascade.flight,HeadCascade.base];omega
  have l : (((-(c.marker-40)-6)*64-1024)/1024).toNat=128*c.d+2 := by
    simp [marker,HeadCascade.left,HeadCascade.flight,HeadCascade.base];omega
  simp [amount,r,l,uVal,dVal,HeadSplit.odd,show (128*c.u+1)%2=1 by omega,
    show 128*c.d%2≠1 by omega]

theorem compares (h : c.Ready v x y q) :
    let s := unpack v (c.marker-40) (c.source+8)
    let a := decide (s.1=s.2.1)
    run v (1+c.time) 0=(!a) ∧
    Written (run v (1+c.time+10)) (-7) (writeX c.k a) a := by
  dsimp only
  rw [h.read]
  simp only [←c.test]
  exact ⟨h.control.read.2,h.write⟩

end Ready
end Rule30.HeadRenew.Input
