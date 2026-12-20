import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestReport

/-!
Causal check only. At the last accumulator visit before the exit
instruction, replace a single physical site. The same exit transfers
the opposite value to both carriers if armed. The ordinary row
and its outputs are already certified without this substitution.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Rule30.Transit.West
open Carrier (ray)
set_option maxRecDepth 4900
set_option maxHeartbeats 2500000

variable {x : Row} {t n r : Nat} {w : Script} {a b : Bool} {p : Int} {u : ListOf}

def changedCell (x : Row) (t : Nat) (d : Bool) := Guard.trial x t (15-↑t) d
def localRow (x : Row) (t : Nat) (d : Bool) := view (changedCell x t d) (-(t:Int))

theorem identical (u : List Commands.Op) {i j : Nat} (e : i%4=j%4) :
    Commands.program u i=Commands.program u j := by
  induction u generalizing i j with
  | nil =>
    rw [Commands.program,Commands.program,reduce,reduce j]
    exact congrArg (ray Carrier.background) e
  | cons q u ih =>
    rw [Commands.program,Commands.program,ih (i:=i+1) (j:=j+1) (by omega)]

theorem single (x : Row) (t : Nat) (d : Bool) :
    changedCell x t d (15-↑t)=d ∧
    ∀i:Int,i≠15-↑t → changedCell x t d i=Rule30.run x t i :=
  ⟨if_pos rfl,fun _ p=>if_neg p⟩

theorem changeInput (h : Gates.Ready (ray x t) (route a) t (Gates.acc b))
    (s : 4∣t) (d : Bool) :
    Gates.Ready (ray (localRow x t d) 0) (route a) 0 (Gates.acc d) := by
  have q : ray (localRow x t d) 0=localRow x t d := by funext i;simp [ray,Rule30.run]
  rw [q]
  have e (i : Int) (l : i<15) : localRow x t d i=ray x t i := by
    rw [localRow,view,(single x t d).2 _ (by omega),ray,show -↑t+i=i-↑t by omega]
  refine ⟨?_,?_⟩
  · intro j hj
    rw [e _ (by omega),h.left _ hj,identical (route a) (i:=t) (j:=0) (by omega)]
  intro i hi
  by_cases l : i=14
  · subst i
    rw [localRow,view,show -(t:Int)+(↑(14:Nat)+1)=15-↑t by omega,(single x t d).1]
    exact (by decide : ∀v:Bool,v=(Gates.acc v).testBit 14) d
  rw [e _ (by omega),h.data.blank _ (by omega) (by omega)]
  exact (by decide +kernel : ∀v:Bool,∀j:Fin 14,false=(Gates.acc v).testBit j.val) d ⟨i,by omega⟩

theorem reroute (h : Gates.Ready (ray x t) (route a) t (Gates.acc b))
    (s : 4∣t) (d : Bool) (k : Nat) :
    let j := 27+4*k
    let z := Rule30.run (changedCell x t d) j
    z (15-↑(t+j:Nat))=d ∧ z (22-↑(t+j:Nat))=(d && a) := by
  have f := (air (changeInput h s d) (by decide)).both k
  have g (i : Int) : ray (localRow x t d) (0+15+(12+4*k)) i =
      Rule30.run (changedCell x t d) (27+4*k) (i-↑(t+(27+4*k):Nat)) := by
    rw [ray,localRow,Guard.probe,Ruler.frame,show 0+15+(12+4*k)=27+4*k by omega]
    congr 1;omega
  rw [g,g] at f
  exact f

theorem Passage.influence (h : Passage x u w a b n r p) (d : Bool) :
    let t := n+16*w.length
    let y := changedCell x t d
    Rule30.run x t (15-↑t)=Gates.result w (Guard.test u b) ∧
    y (15-↑t)=d ∧ (∀i:Int,i≠15-↑t → y i=Rule30.run x t i) ∧
    ∀k,let j := 27+4*k; let z := Rule30.run y j
       z (15-↑(t+j:Nat))=d ∧ z (22-↑(t+j:Nat))=(d && a) := by
  have q := h.gate
  rw [Piped,program] at q
  have y := q.run
  rw [Gates.compute,Gates.length,←Carrier.add] at y
  exact ⟨y.data.value,(single _ _ _).1,(single _ _ _).2,reroute y (by have:=h.phase;omega) d⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
