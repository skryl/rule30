import Rule30.DoubleTapePentParcelEdit

/-!
Each packet transition is a permutation. A changed literal therefore
changes the current and every later output exactly when its entering
packet is not 4. All unread passes run at their original dates.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Parcel
open Two.Feedback
open Flash (alarm Seen)
set_option Elab.async false

theorem same_label (s r : State) : label s=label r ↔ s=r := by decide +revert +kernel

theorem same_action (w : List Bool) (s r : State) : Five.eval w s=Five.eval w r ↔ s=r := by
  induction w generalizing s r with
  | nil => rfl
  | cons b w ih =>
    rw [Five.eval,Five.eval,ih]
    exact (show ∀ b s r,Five.act b s=Five.act b r ↔ s=r by decide +kernel) b s r

theorem change (u w : List Bool) (b : Bool) (s : State) :
    edited u w b s=label (Five.eval (u++b::w) (label s)) ↔ Five.eval u (label s)=4 := by
  rw [edited,same_label,Five.compose,Five.compose,Five.eval,Five.eval,same_action]
  exact (show ∀ b s,Five.act (!b) s=Five.act b s ↔ s=4 by decide +kernel) b _

def onset (v : Words) (j i : Nat) := Stream.clock (plan v) j+tick i
def changed (v : Words) (s : State) (j i : Nat) :=
  Recurrent.toggle (run (input v s) (onset v j i)) (site i)
def before (v : Words) (s : State) (j : Nat) (u : List Bool) :=
  Five.eval u (label (Stream.state (plan v) s j))
def age (v : Words) (j i t : Nat) := t-onset v j i

variable {v : Words} {s : State} {u w : List Bool} {b : Bool} {j k : Nat}

theorem equal_next (v : Words) (k : Nat) (s r : State) :
    (plan v k).next s=(plan v k).next r ↔ s=r := by
  rw [plan,next (small _ _),next (small _ _),same_label,same_action,same_label]

theorem after_onset (e : payload v j=u++b::w) :
    onset v j u.length≤Tempo.stamp (plan v) j ∧
    onset v j u.length≤Stream.clock (plan v) (j+1) := by
  have l := small v j
  rw [e,List.length_append,List.length_cons] at l
  rw [onset,tick,Tempo.stamp,Flash.elapsed,Stream.clock,Loop.period]
  omega

theorem path (e : payload v j=u++b::w) (s : State) (l : j≤k) :
    let z := changed v s j u.length
    let p := plan v
    let atTime := age v j u.length
    ∃ r,Seen (p k).device.cost (run z (atTime (Tempo.stamp p k))) r ∧
      Stream.Ready p (k+1) (run z (atTime (Stream.clock p (k+1)))) r ∧
      (r=Stream.state p s (k+1) ↔ before v s j u=4) := by
  dsimp only [age]
  induction l with
  | refl =>
    have h := (Stream.execute (plan v) s j).1
    have d := h.prepared
    have m := small v j
    rw [show plan v j=block (u++b::w) by rw [plan,e]] at d
    rw [e] at m
    have a := switch d h.2 m
    dsimp only at a
    refine ⟨edited u w b (Stream.state (plan v) s j),?_,?_,?_⟩
    · rw [Tempo.stamp,changed,onset,run_add,Nat.add_sub_add_left]
      rw [show plan v j=block (u++b::w) by rw [plan,e],cost m]
      exact a.1
    · rw [Stream.clock,changed,onset,run_add,Nat.add_sub_add_left,
        Loop.period,show plan v j=block (u++b::w) by rw [plan,e],cost m]
      exact a.2
    rw [Stream.state,show plan v j=block (u++b::w) by rw [plan,e],next m]
    exact change _ _ _ _
  | @step k l ih =>
    change j≤k at l
    obtain ⟨r,_,h,c⟩ := ih
    have lag : onset v j u.length≤Stream.clock (plan v) (k+1) := by
      have a := Stream.later (plan v) (j+1) (k-j)
      rw [show j+1+(k-j)=k+1 by omega] at a
      have := (after_onset e).2
      omega
    have step (a : Nat) :
        Stream.clock (plan v) (k+1)+a-onset v j u.length=
          Stream.clock (plan v) (k+1)-onset v j u.length+a := by omega
    refine ⟨(plan v (k+1)).next r,?_,?_,?_⟩
    · rw [Tempo.stamp,step,run_add]
      exact Flash.emitted h.prepared h.2 rfl
    · rw [Stream.clock,step,run_add]
      exact h.step.2
    rw [Stream.state,equal_next,c]

theorem persists (e : payload v j=u++b::w) (s : State) (l : j≤k) :
    let p := plan v
    (alarm (p k).device.cost (Stream.state p s (k+1))).fires
      (run (changed v s j u.length) (age v j u.length (Tempo.stamp p k))) ↔
        before v s j u=4 := by
  obtain ⟨_,a,_,h⟩ := path e s l
  exact a.read.trans h

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Parcel
