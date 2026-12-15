import Rule30.ForwardLoomLensGate

/-! On this installation the two-cell test is 01 in increasing
site order. The last zero is already supplied by the common
stationary receiver pad. -/
namespace Rule30.SparseTag.Ratio.Lens
open ForwardLoom
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch phase)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Focus.Path (state live elapsed reaches)
open Balance (Station)

def lit (x : Row) (r : Int) := x r=true ∧ x (r-1)=false

theorem label (x : Row) (r : Int) : lit x r ↔ Glass.read x r=(true,false) := by
  cases e : x r <;> simp [lit,Glass.read,e]

theorem ordinary (x : Row) (t : Nat) (r : Int) :
    lit (run x t) (r+↑t) ↔ lit (Ruler.frame x t) r := by
  rw [lit,lit,Ruler.frame,Ruler.frame,show r+↑t-1=r-1+↑t by omega]

private theorem pad {x : Row} {w : Weave.Script} {k : Nat}
    (h : Balance.Setup x w k) : x (Scale.pin w-1)=false := by
  rw [Scale.pin,show Scale.start w+957-1=Scale.start w+↑(956:Nat) by omega]
  exact (h.1.2 956 (by omega)).trans (by decide +kernel)

variable (n : Nat) (b : Bool) {i : Nat}

theorem contact :
    let s := station n
    run (start n b) s.ticks (s.point-1)=false ∧
    (lit (run (start n b) s.ticks) s.point ↔ b=true) := by
  have g : run (start n b) (station n).ticks ((station n).point-1)=false :=
    pad ((station n).installed (entry n b))
  refine ⟨g,?_⟩
  rw [lit,g,pin];simp

theorem available (l : i<index n) : Glass.Local phaseFlag (clock n b) i :=
  ForwardLoom.Lens.light (station n) (dyadic n) (select n) (launch 0 (raw n b))
    (by change 3*i+4≤3*index n+1;omega) (all n (by omega))

theorem prior (l : i<index n) (a : live program (raw n b) i)
    {v : Bits} {d : Bool} (g : (state program (raw n b) i).tape=d::v) :
    let c := clock n b
    let x := c.row (elapsed program (raw n b) i)
    x (Glass.slot c i)=d ∧
    (lit x (Glass.slot c i) ↔ Mark (state program (raw n b) i)) := by
  obtain ⟨z,e⟩ := reaches a
  rw [g] at e
  have u := (available n b l).fired (n:=elapsed program (raw n b) i) e
  refine ⟨congrArg Prod.fst u,?_⟩
  rw [label,u]
  change _ ↔ _=target.mark ∧ _=some true
  rw [g,z]
  simp [phaseFlag,and_comm]

theorem lastHead (d : Bool) (v : Bits) (u : Nat)
    (e : launch 0 (raw n b)+u=launch (address n) (d::v)) :
    (clock n b).row u ((clock n b).tap (address n+1))=d := by
  have h := (ForwardLoom.Lens.ready (panel n) (select n) 0
    (all n (Nat.le_refl (index n)))).atHead d v
  rw [ForwardLoom.Lens.slot,Glass.read,Glass.slot] at h
  rw [selected]
  have l := ForwardLoom.Lens.trace (station n) (dyadic n) (select n)
    (launch 0 (raw n b)) u (station n).ray (Int.le_refl _)
  rw [e,show (station n).ray+(station n).shift=(station n).ref.tap ((station n).address+1)
    by unfold Station.shift;omega] at l
  rw [show (station n).ref=panel n from rfl,show (station n).address=address n from rfl,
    address] at l
  exact l.trans (Prod.mk.inj h).1

end Rule30.SparseTag.Ratio.Lens
