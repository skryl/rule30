import Rule30.CollisionLineSingle
import Rule30.DoubleRelayBobbinUniversal

/-! All finite programs enter one 719-label table through one
unary integer. The horizon k is in interpreter instructions.
An existential k still selects a different finite installation.
The fixed detector on that installation requires no external timer. -/
namespace Rule30.Collision.Tree.Ranges.Line.Interpreter
open TritLatch DoubleRelay.Bobbin
set_option Elab.async false

def word (k n : Nat) := commands Universal.program k Universal.entry n
def input (k n : Nat) := panel Universal.program k Universal.entry n
def date (k : Nat) := ticks Universal.program k Universal.entry+21

theorem limit (k n : Nat) :
    (word k n).length≤2*k+5 ∧ date k≤432*k+1101 ∧
    ((encoding (load Universal.program k Universal.entry n)).data []).length≤159406+62428*k :=
  ⟨by rw [word,number];exact (linear _ _ _).1,(linear _ _ _).2,patchBound _ _ _ _⟩

theorem oneCopy (k : Nat) :
    ∃d≤k,∀n,diff (word k n) (word k (n+1))=if n<d then 1 else 0 :=
  single _ _ _

theorem capped (k n : Nat) : input k (min k n)=input k n := cappedPanel _ _ _ _

theorem exact (k n t : Nat) :
    pulse.fires (run (input k n) t) ↔
      date k≤t ∧ (t-date k)%17=0 ∧
        byTick Universal.program ⟨Universal.entry,n,0⟩ k :=
  Line.exact _ _ _ _ _

theorem bounded (k n : Nat) :
    pulse.eventually (input k n) ↔ byTick Universal.program ⟨Universal.entry,n,0⟩ k :=
  Line.bounded _ _ _ _

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

def seed (k : Nat) := input k (min k (Universal.number p s))

theorem budget (k : Nat) :
    pulse.eventually (seed p s k) ↔ byTick Universal.program (Universal.initial p s) k := by
  rw [seed,capped,bounded]
  rfl

theorem increasing {j k : Nat} (l : j≤k) (h : pulse.eventually (seed p s j)) :
    pulse.eventually (seed p s k) := by
  obtain ⟨t,v,a⟩ := (budget p s j).mp h
  exact (budget p s k).mpr ⟨t,Nat.le_trans v l,a⟩

theorem family :
    (∃k,pulse.eventually (seed p s k)) ↔ Halts (Two.step p) (Two.stopped p) s := by
  simp only [budget,through]
  exact Universal.fixed p s

theorem eight :
    (∃k,pulse.eventually (seed p s k)) ↔
      Halts CTS.next CTS.halted
        (CTS.initial (Track.Binary.source Universal.program)
          (Track.Binary.input Universal.program (Universal.initial p s))) :=
  (family p s).trans ((Universal.fixed p s).symm.trans
    (Track.Binary.correct Universal.program (Universal.initial p s)).symm)

end Rule30.Collision.Tree.Ranges.Line.Interpreter
