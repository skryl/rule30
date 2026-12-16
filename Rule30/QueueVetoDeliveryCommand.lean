import Rule30.QueueVetoDeliveryHistory

/-! Both tests occur on genuine generated launches and finish
before the next command. A fixed odd slowdown leaves the taps
in place. The stationary circuit receives no command clock. -/
namespace Rule30.QueueVeto.Delivery
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Copper.GuardRetry (program current input tag active)
open Queue.Binary (State)
open Queue.Fast (shape raw)

variable (b : Bool) (n : Nat)

theorem loaded : Queue.Binary.Loaded (clock b n) program := (ready b n).table
theorem epoch : (clock b n).E=age 0 (input b) := (ready b n).ageZero

theorem command (i : Nat) :
    let c := clock b n
    let t := stamp b i
    let s := current b i
    State c s t ∧ parse c (raw program).length (c.row t) i s.tape=true ∧
    ∃ k, 0<k ∧ (∀d, Move c (shape program) (c.row t) d ↔ d=k) ∧
      t+k=stamp b (i+1) ∧ State c (CTS.next s) (t+k) :=
  Queue.Binary.move (loaded b n) (epoch b n) (active b (i+1))

theorem unique (i j : Nat) (v : Word) :
    let c := clock b n
    parse c (raw program).length (c.row (stamp b i)) j v=true ↔ i=j ∧ v=(current b i).tape := by
  obtain ⟨_,u,z⟩ := Queue.Binary.reaches (epoch b n) (active b i)
  exact Queue.Binary.parsed _ u z j v

theorem elapsedStep (i : Nat) : stamp b i+2^i≤stamp b (i+1) := by
  let s := current b i
  have h := active b (i+1) i (by omega)
  obtain ⟨u,v,r⟩ : ∃u v, s.tape=u::v := List.exists_cons_of_ne_nil h
  obtain ⟨_,d,l⟩ := Queue.Binary.reaches (epoch b 0) (active b i)
  change (clock b 0).E+stamp b i=age i s.tape at d
  change s.tape.length≤_ at l
  rw [r] at d l
  have m := Queue.Binary.rawMove _ (loaded b 0) d l
  obtain ⟨_,_,k,_,p,w,_⟩ := command b 0 i
  have z : k=Queue.Binary.cost program i u v := (m k).mp ((p k).mpr rfl)
  rw [←w,z]
  apply Nat.add_le_add_left
  unfold Queue.Binary.cost Queue.Binary.pop
  split <;> omega

theorem ordered (i j : Nat) (l : i<j) : tick b i<tick b j :=
  Nat.mul_lt_mul_of_pos_left
    (Queue.Binary.earlier (loaded b 0) (epoch b 0) (active b j) l)
    (Nat.mul_pos (by decide) positive)

theorem inTime (w : Job) (u : w.c.P=rate) (e : w.t=tick b w.i) (i : 7≤w.i) :
    w.atWire+72<tick b (w.i+1) := by
  have q := w.stage.distances.2.2.2
  change w.stage.endAt≤2*(w.c.P*2^(w.i+1))+5 at q
  rw [u,Nat.pow_succ,←Nat.mul_assoc rate (2^w.i)] at q
  have d := Nat.mul_le_mul_left rate (elapsedStep b w.i)
  rw [Nat.mul_add] at d
  have p : 128≤rate*2^w.i :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) i)
      (Nat.le_mul_of_pos_left _ positive)
  rw [Job.atWire,e,tick,tick,stride,Nat.mul_assoc,Nat.mul_assoc]
  omega

theorem openTime (j : Nat) : (trial b j).atWire+72<tick b (early j+1) :=
  inTime b (trial b j) (history b j).speed (schedule b j).1
    (by change 7≤early j;unfold early;omega)

theorem sendTime : (last b n).atWire+72<tick b (late n+1) :=
  inTime b (last b n) (history b (n+1)).speed (schedule b n).2
    (by change 7≤late n;unfold late;omega)

end Rule30.QueueVeto.Delivery
