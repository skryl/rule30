import Rule30.TrackSpoolSpindleBurstRun

/-!
A single raw intervention after the first high-phase tick exchanges
the short and long branches. It also changes the entire downstream
set of accepted X outputs on an odd lane, without loading any new
copy of the symbol.
-/
namespace Rule30.TrackSpool.Spindle.Burst
open HiddenTile (Strip)
open HiddenTile.Cascade (change)
open StripPlan (Part)
open Pass (Letter printed)
open Ruler (frame)
set_option maxHeartbeats 3500000

def trialY (z : Row) (j : Int) (n : Nat) :=
  readY (frame z 6) (j-14)++stream spotY (frame z 23) (j-39) n++
    paper (frame z 6) (j-14) 4
def trialZ (z : Row) (j : Int) (n : Nat) :=
  readZ (frame z 16) (j-27)++stream spotZ (frame z 23) (j-39) n

theorem changeHeader : ∀a b : Bool,∀u : Fin 16,
    let y := 2^14*(2^8*u.val+letter a)+send none true
    (Quotient.Delay.Select.advance y 1).testBit 18=a ∧
    (Quotient.Delay.Select.advance
      (change (Quotient.Delay.Select.advance y 1) 18 b) 6)%4096=first none (some b) := by
  decide +kernel

variable {x : Row} {j : Int} {a : Bool} {keep : Bool} {ps : List Part}
  {P : HiddenTile.Ivy.Fifo.Word}

theorem edit (h : Letter x j (some a))
    (s : StripPlan.Ready x j (p none true::ps)) (b : Bool) :
    frame x 1 (j+4)=a ∧
    Y (frame (First x j b) 6) (j-14) none (some b) ∧
    StripPlan.Ready (frame (First x j b) 6) (j-14) ps := by
  have g := table none (some a) false
  obtain ⟨u,v⟩ := room h g.1 4
  have d := HiddenTile.Pace.join s.first v (p none true).bound
  have o := Quotient.Delay.Select.steps d 1
  have e := HiddenTile.Cascade.edit o 18 b
  have l := o 18 (by change 18<14+(8+4)-2*1;decide)
  rw [show j-↑(p none true).width+↑(18:Nat)=j+4 by change j-14+18=j+4;omega] at e l
  obtain ⟨c,f⟩ := changeHeader a b u
  refine ⟨l.trans c,(Quotient.Delay.Select.steps e 6).trim (Nat.le_refl _) f,?_⟩
  have w : StripPlan.Ready (frame x 7) (j-14) ps :=
    s.again (by intro i k;change i+14<2*7 at k;omega)
  intro i t
  rw [First,distant _ _ (by omega),←Ruler.add]
  exact w i t

theorem feedback (h : Letter x j (some a))
    (s : StripPlan.Ready x j (program true keep P)) (b : Bool) :
    let z := First x j b
    frame x 1 (j+4)=a ∧ z (j+4)=b ∧ (∀i,i≠j+4 → z i=frame x 1 i) ∧
    trialY z j P.length=capture P b ∧
    trialZ z j P.length=(if keep then result P b else []) := by
  simp only [program,parts,List.cons_append,List.nil_append] at s
  obtain ⟨e,y,d⟩ := edit h s b
  obtain ⟨q,g⟩ := y.consume d
  obtain ⟨f,v⟩ := q.recover g
  rw [←Ruler.add,show j-14-13=j-27 by omega] at q
  rw [←Ruler.add,←Ruler.add,show j-14-13-12=j-39 by omega] at f v
  obtain ⟨u,l⟩ := sweep f v
  refine ⟨e,by rw [First,HiddenTile.Cascade.set,if_pos rfl],
    fun i g => by rw [First,HiddenTile.Cascade.set,if_neg g],?_⟩
  rw [trialY,trialZ,show 23=6+(10+7) by rfl,show 16=6+10 by rfl,
    q.read,y.read,y.stop,u,l]
  cases b <;> cases keep <;>
    simp [printed,capture,result,DoubleRelay.Bobbin.Track.emit,emit,accept,input,DoubleRelay.Bobbin.Weave.input]

end Rule30.TrackSpool.Spindle.Burst
