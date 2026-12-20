import Rule30.BobbinLogicTailBoundaryPulsePostWire

/-! Two states differ at a single initial cell. One has a perpetual
clock and never fires. The other generates the full underflow alarm
after arbitrarily many stationary beats. The detector and backgrounds
are fixed across all choices of the timer length. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post.Pin
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem literal (m : Nat) (b : Bool) (j : Nat) :
    seed m b j=if j=Field.width (pad m) then b else seed m false j := by
  by_cases l : j<Field.width (pad m)
  · rw [seed,seed,if_neg (by omega)]
    exact Field.early _ _ _ _ l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [seed,seed,Field.late,Field.late,one]
  simp

theorem only (m : Nat) (b : Bool) (i : Int) :
    row m b i=if i=pin m then b else row m false i := by
  have e : pin m= -shift m-↑(Field.width (pad m)) := by
    unfold pin shift span blocks;omega
  rw [row,row,HiddenTile.Fir.view,HiddenTile.Fir.view,Toggle.board,Toggle.board]
  split
  · rw [if_neg (by omega)]
  rw [literal]
  simp only [show (-(shift m+i)).toNat=Field.width (pad m) ↔ i=pin m by omega]

theorem stableSeed (m : Nat) : Stable (seed m false) := by
  have e (n : Nat) : Stable (Charge.gains n (prefixTape Reset.route stock)) := by
    induction n with
    | zero => exact prepend _ stable
    | succ n ih => exact prepend _ ih
  rw [seed,clear,west]
  exact prepend _ (prepend _ (e _))

theorem perpetual (m : Nat) : frame (row m false) 12=row m false := by
  have q := installed (seed m false)
  have u : frame (Toggle.board (seed m false)) 12=Toggle.board (seed m false) := by
    funext j
    by_cases l : 0<j
    · exact (periodic q.1 1 j l).trans (q.1 j l).symm
    have g := Toggle.clock q.1 1
    rw [q.2,stack,Field.cycle (stableSeed m)] at g
    have e := congrFun (g.trans q.2.symm) (-j).toNat
    rw [western,western,show -↑(-j).toNat=j by omega] at e
    exact e
  funext i
  rw [row,Ruler.frame,HiddenTile.Fir.view_run,HiddenTile.Fir.view,
    HiddenTile.Fir.view,←Int.add_assoc]
  exact congrFun u _

theorem quiet (m t : Nat) : ¬detector.fires (Rule30.run (row m false) t) := by
  apply forbidden
  have e : frame (row m false) (t+12)=frame (row m false) t := by
    rw [Nat.add_comm,Ruler.add,perpetual]
  have g := congrFun e (-795-↑t)
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,
    show -795-↑t+↑(t+12:Nat)= -795+(↑(12:Nat):Int) by omega,run_add] at g
  exact g

theorem firstWindow (m : Nat) :
    (∀t,t<start (m+1) → ¬detector.fires (Rule30.run (row m true) t)) ∧
    detector.fires (Rule30.run (row m true) (fire (m+1))) :=
  ⟨fun _ l => avoided (launch m) l,raised (launch m)⟩

theorem eventual (m : Nat) (b : Bool) :
    detector.eventually (row m b) ↔ b=true := by
  cases b with
  | false => exact iff_of_false (fun ⟨t,h⟩ => quiet m t h) (by decide)
  | true => exact iff_of_true ⟨_,(firstWindow m).2⟩ rfl

end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post.Pin
