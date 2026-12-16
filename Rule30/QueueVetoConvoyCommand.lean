import Rule30.QueueVetoConvoyHistory

/-! Every selected trial is an actual command launch on one queue.
All 72 ticks of its local response fit before the next command. -/
namespace Rule30.QueueVeto.Convoy
open Rotor.Front.Pair.Compass hiding after
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
set_option maxRecDepth 8192
open Delivery (flight kind toe mouth duration wait span Passage Ready value
  Stock response switch)
open Queue.Binary (State)
open Queue.Fast (shape raw)

variable (b : Bool) (n : Nat)

theorem loaded : Queue.Binary.Loaded (clock b n) program := (ready b n).table
theorem epoch : (clock b n).E=age 0 (input b n) := (ready b n).ageZero

theorem command (i : Nat) :
    let c := clock b n
    let t := stamp b n i
    let s := current b n i
    State c s t ∧ parse c (raw program).length (c.row t) i s.tape=true ∧
    ∃ k, 0<k ∧ (∀d, Move c (shape program) (c.row t) d ↔ d=k) ∧
      t+k=stamp b n (i+1) ∧ State c (CTS.next s) (t+k) :=
  Queue.Binary.move (loaded b n) (epoch b n) (active b n (i+1))

theorem unique (i j : Nat) (v : Word) :
    let c := clock b n
    parse c (raw program).length (c.row (stamp b n i)) j v=true ↔ i=j ∧ v=(current b n i).tape := by
  obtain ⟨_,u,z⟩ := Queue.Binary.reaches (epoch b n) (active b n i)
  exact Queue.Binary.parsed _ u z j v

theorem elapsedStep (i : Nat) : stamp b n i+2^i≤stamp b n (i+1) := by
  let s := current b n i
  have h := active b n (i+1) i (by omega)
  obtain ⟨u,v,r⟩ : ∃u v, s.tape=u::v := List.exists_cons_of_ne_nil h
  obtain ⟨_,d,l⟩ := Queue.Binary.reaches (epoch b n) (active b n i)
  change (clock b n).E+stamp b n i=age i s.tape at d
  change s.tape.length≤_ at l
  rw [r] at d l
  have m := Queue.Binary.rawMove _ (loaded b n) d l
  obtain ⟨_,_,k,_,p,w,_⟩ := command b n i
  have z : k=Queue.Binary.cost program i u v := (m k).mp ((p k).mpr rfl)
  rw [←w,z]
  apply Nat.add_le_add_left
  unfold Queue.Binary.cost Queue.Binary.pop
  split <;> omega

theorem ordered (i j : Nat) (l : i<j) : tick b n i<tick b n j :=
  Nat.mul_lt_mul_of_pos_left
    (Queue.Binary.earlier (loaded b n) (epoch b n) (active b n j) l)
    (Nat.mul_pos (by decide) speed)


theorem inTime (j : Nat) (l : j≤n+1) :
    (trial b n j).atWire+72<tick b n (index n j+1) := by
  let w := trial b n j
  have q := w.distances.2.2.2.2
  change w.endAt≤6*((history b n j).c.P*2^(index n j+1))+5 at q
  rw [(history b n j).speed,Nat.pow_succ,←Nat.mul_assoc rate (2^(index n j))] at q
  have d := Nat.mul_le_mul_left rate (elapsedStep b n (index n j))
  rw [Nat.mul_add] at d
  have p : 128≤rate*2^(index n j) :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (show 7≤index n j by
      unfold index batchAt second;omega)) (Nat.le_mul_of_pos_left _ speed)
  change date b n j+w.endAt+72<_
  rw [schedule _ _ _ l,tick,tick,stride,Nat.mul_assoc,Nat.mul_assoc]
  omega

theorem order (j : Nat) (l : j≤n) :
    (trial b n j).atWire+72<(last b n).t := by
  change _<date b n (n+1)
  rw [schedule _ _ _ (Nat.le_refl _)]
  exact Nat.lt_trans (inTime b n j (by omega))
    (ordered b n _ _ (by unfold index batchAt;omega))

theorem launch (j : Nat) (l : j≤n+1) :
    let i := index n j
    let c := clock b n
    let x := c.row (stamp b n i)
    (input b n).length≤i ∧
    x (c.tap (i+1))=(!b) ∧ x (c.tap (i+2))=false ∧ x (c.tap (i+3))=control b n j ∧
    ∃ v, parse c (raw program).length x i ((!b)::false::control b n j::v)=true := by
  obtain ⟨v,u⟩ := uniform b n j l
  dsimp only
  refine ⟨by rw [sizes];unfold index batchAt second;omega,?_,?_,?_,
    v,(unique b n _ _ _).mpr ⟨rfl,u.symm⟩⟩
  all_goals
    rw [Clock.row,clock,Board.stretched]
    change frame (ready b n).c.x (tick b n (index n j)) _=_
    rw [←schedule _ _ _ l]
    have e := (preserved b n j l).triple
    rw [(measured b n j l).1,(measured b n j l).2] at e
  · exact e.1
  · exact e.2.1
  exact e.2.2

theorem throughout (j t : Nat) (l : j≤n+1) (u : t≤flight (trial b n j).g) :
    let w := trial b n j
    let c := clock b n
    let y := frame (c.row (stamp b n w.i)) t
    y (c.tap (w.i+1)-2*↑t)=(!b) ∧ y (c.tap (w.i+3))=control b n j ∧
    ∀i,c.tap (w.i+3)<i → i<c.tap (w.i+1)-2*↑t → y i=false := by
  dsimp only
  have h := aligned b n j l
  have r : (clock b n).row (stamp b n (trial b n j).i)=
      frame (ready b n).c.x (trial b n j).t := by
    change frame (ready b n).c.x (tick b n (index n j))=_
    rw [←schedule _ _ _ l];rfl
  rw [r,h.rays.1,h.rays.2.2,←(measured b n j l).1,←(measured b n j l).2]
  exact (preserved b n j l).path.travel t u

end Rule30.QueueVeto.Convoy
