import Rule30.DoubleTapePentFlashGap

/-!
All-time stationary recognition of every output label of an
unmodified five-state stream with a common cost up to forty turns.
In particular this includes every literal and arithmetic command.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash
open Two.Feedback
set_option Elab.async false

def Regular (k : Nat) (p : Stream) := ∀ i,(p i).device.cost=k

variable {x y : Row} {s q r : State} {p : Stream} {v : Loop} {k i t : Nat}

theorem Regular.step (h : Regular k p) (i : Nat) : (p i).period=period k := by
  rw [Loop.period,h i];rfl

theorem Regular.clock (h : Regular k p) (i : Nat) : Stream.clock p i=period k*i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Stream.clock,ih,h.step,Nat.mul_succ]

theorem emitted (d : Down x (v.make y)) (h : Mode x s) (l : v.device.cost=k) :
    Seen k (run x (elapsed k)) (v.next s) := by
  have a := v.device.run (Loop.released (p:=v) d h)
  change Five.Held (Recurrent.frame (port x 41) v.device.cost) (supply v.drift y)
    (v.device.action (label s)) at a
  rw [Loop.drift,l,at533,Three.Cards.recurrent_after,Five.Guarded.after_after] at a
  have g := opening (q:=v.next s) (d:=drift k) (y:=y) (by rw [Loop.next,encode_decode];exact a)
    (x:=Five.Guarded.after x (533+13*k) (781+19*k))
  rw [Five.Guarded.after_after,show 533+13*k+455=elapsed k by unfold elapsed;omega,
    show 781+19*k+611=elapsed k+drift k by unfold elapsed drift;omega] at g
  exact seen g

theorem date_eq (k i : Nat) : date k i=period k*i+elapsed k := rfl

theorem Regular.mark (h : Regular k p) (s : State) (i : Nat) :
    Seen k (run (Stream.input p s) (date k i)) (Stream.state p s (i+1)) := by
  have a := (Stream.execute p s i).1
  rw [h.clock] at a
  rw [date_eq,run_add,Stream.state]
  exact emitted a.prepared a.2 (h i)

theorem nearby (hi : k≤40) (t : Nat) :
    ∃ i, date k i≤t+4379 ∧ t≤date k i+4379 := by
  let u := t+4379-elapsed k
  have h := Nat.mod_add_div u (period k)
  have b := Nat.mod_lt u (show 0<period k by unfold period;omega)
  have e : elapsed k≤1508 ∧ period k≤8756 := by unfold elapsed period;omega
  have d : u+elapsed k=t+4379 := by unfold u;omega
  refine ⟨u/period k,?_⟩
  rw [date_eq];omega

theorem live (h : Regular k p) (hi : k≤40) (s q : State) (t : Nat) :
    (alarm k q).fires (run (Stream.input p s) t) ↔
      ∃ i,t=date k i ∧ Stream.state p s (i+1)=q := by
  constructor
  · intro a
    obtain ⟨i,l,m⟩ := nearby hi t
    exact ⟨i,((h.mark s i).window l m).mp a⟩
  rintro ⟨i,rfl,e⟩
  exact (h.mark s i).read.mpr e

theorem literal_run (b : Nat → Bool) (s q : State) (t : Nat) :
    (alarm 5 q).fires (run (Stream.input (fun i => literal (b i)) s) t) ↔
      ∃ i,t=6201*i+1053 ∧ Stream.state (fun i => literal (b i)) s (i+1)=q :=
  live (p:=fun i => literal (b i)) (k:=5) (fun _ => rfl) (by decide) s q t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash
