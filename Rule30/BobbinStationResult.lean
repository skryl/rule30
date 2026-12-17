import Rule30.BobbinStationStored
import Rule30.BobbinStationTransport

/-!
At every new address four physical samples agree with four ordered
high commands of the same five-rule tape. At the chosen crossing the
stationary alarm detects exactly exhaustion of that tape.
-/
namespace Rule30.Quad.Command.BobbinStation.Home
open Flight (span site)
open ForwardLoom.Bobbin
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Action (Gate nand)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

def gates : List Gate := [nand 0 1,nand 2 2]
def tape (p q : Bool) := Exact.install Exact.verdict [p,q] gates
def high (p q : Bool) := Exact.date Exact.verdict [p,q] gates

def samples (f : Nat → Row) : Word := [f 8 1,f 552 1,f 5992 1,f 6256 6]

variable (m n k : Nat) (p q : Bool)

theorem width (b c : Bool) : (tape p q).length=(tape b c).length :=
  Exact.sameWidth _ _ _ _ _ rfl rfl

theorem verdict : (∃ t,line ForwardLoom.Bobbin.source (tape p q) t=[]) ↔ (p && q)=true := by
  rw [tape,Exact.decision]
  exact iff_of_eq (congrArg (fun b => b=true)
    (show Exact.outcome [p,q] gates=(p && q) by cases p <;> cases q <;> rfl))

theorem trace (bound : 6352≤m) :
    samples (copy m n k p q)=Action.result [p,q] gates := by
  obtain ⟨a,b,_,_,_,c,d,_⟩ := recurring m n p q bound k
  rw [samples,a,b,c,d]
  cases p <;> cases q <;> rfl

theorem selected (bound : 6352≤m) (i : Fin 4) :
    let d := (samples (copy m n k p q))[i.val]'(by show i.val<4;exact i.isLt)
    let t := high p q i.val
    Fifo.phase t=Exact.phaseOf d ∧ ∃ys,line ForwardLoom.Bobbin.source (tape p q) t=true::ys ∧
      line ForwardLoom.Bobbin.source (tape p q) (t+1)=ys++Exact.mark d := by
  have w := congrArg (fun a : Word => a[i.val]?) (trace m n k p q bound)
  dsimp only at w
  rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem i.isLt,Option.some.injEq] at w
  rw [w]
  exact Exact.generated _ _ _ _ i.isLt

theorem chronological (i j : Fin 4) (lt : i.val<j.val) :
    high p q i.val<high p q j.val := Exact.increasing _ _ _ _ _ lt j.isLt


theorem exactReport :
    (∃ t,line ForwardLoom.Bobbin.source (tape p q) t=[]) ↔
      Pair.detector.eventually (startRow m n p q) := by
  rw [verdict]
  constructor
  · exact fun h => ⟨span m n+6256,(approaching m n p q _).mpr ⟨rfl,h⟩⟩
  rintro ⟨t,h⟩
  exact ((approaching m n p q _).mp h).2

/-- On one installation the first k+1 storage events can all be placed
farther west than any prescribed distance, and each can redirect the
same stationary decision when tested in its own diagnostic copy. -/
theorem distance (bound : 6352≤m) (r : Nat) :
    ∃ n : Nat, ∀ i≤k,
      site m n i 1081< -(r:Int) ∧ site m n i 537< -(r:Int) ∧
      (∀ b c, Pair.detector.fires
        (run (replace m n i b c) (span m n+6256-loadTime m i)) ↔ (b && c)=true) := by
  let d := 1082+r
  refine ⟨k+d,?_⟩
  intro i hi
  have a : span m (k+d)=span m k+span m d := Nat.add_mul _ _ _
  have l : d≤span m d := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have q : span m i≤span m k := Nat.mul_le_mul_right _ hi
  unfold d at *
  exact ⟨by unfold site;omega,by unfold site;omega,
    fun b c => stationary m _ i b c bound (by omega)⟩

end Rule30.Quad.Command.BobbinStation.Home
