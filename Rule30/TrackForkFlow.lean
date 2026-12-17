import Rule30.TrackForkReuse

/-! The carrier test also applies to all earlier live transfers on
the same installed rows. Neither program modifies any input letter
or any measured bank during these transfers. -/
namespace Rule30.TrackFork
open TrackBrake
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {x : Row} {z : Int} {d k h i r : Nat} {b e q a p : Bool} {w : Word}

theorem Covers.clean (g : Covers x z d h b e q) (l : k<2*d+2) (u : k+1≤2*h+1)
    (j : Int) (m : -168≤j) (v : j<40) :
    run x (clock k) (z-clock k+j)=digit (state b (phase k)) j := by
  rw [show z-clock k+j=z+j-clock k by omega]
  change view x (clock k) (z+j)=_
  rw [←running b k j (by omega)]
  apply cone
  intro i s t
  rw [g _ (by unfold stop clock at *;omega) (by omega),field]
  split
  · exact shield _ _ _ _ _ (by unfold stop clock at *;omega)
  exact simple _ _ _ (by unfold release clock at *;omega)

theorem Covers.fault (g : Covers x z d h true e q) (l : k<2*d+2) (u : k+1≤2*h+1) :
    observe x z (clock k)=single true (phase k) ∧
    observe x z (clock (k+1))=single true (phase (k+1)) ∧
    watch (cut (run x (clock k)) (z-clock k)) (z-clock k) 84=(false,false,false) := by
  rw [g.early (k:=k) (by omega),g.early (k:=k+1) (by omega),
    show pulse true h k=true by simp [pulse,show k≤2*h+1 by omega],
    show pulse true h (k+1)=true by simp [pulse,u]]
  refine ⟨rfl,rfl,?_⟩
  rw [←cut_read (phase k)]
  apply transfer
  intro j m v
  rw [cut,notched,g.clean l u _ (by omega) v]
  simp only [Int.add_right_inj]

theorem earlier_reuse (v : w[i]?=some a) (l : k<2*d+2)
    (u : k+1≤2*depth (d+1) i+1) :
    let x := board p d w
    let z := point d i (2+a.toNat)
    observe x z (clock k)=single true (phase k) ∧
    observe x z (clock (k+1))=single true (phase (k+1)) ∧
    watch (cut (run x (clock k)) (z-clock k)) (z-clock k) 84=(false,false,false) := by
  have g := slot (d:=d) (p:=p) (r:=2+a.toNat) v (by cases a <;> decide)
  rw [show raw a (2+a.toNat)=true by simp [raw]] at g
  exact g.fault l u

theorem same_before (v : w[i]?=some a) (u : r<12) (l : k≤2*d+2) :
    observe (board true d w) (point d i r) (clock k)=
      observe (board false d w) (point d i r) (clock k) :=
  ((slot v u).early l).trans ((slot v u).early l).symm

/-- Even at the switch date the program changes only the negative
side of a live lane. The entire 40-bit positive-side state agrees. -/
theorem at_switch (v : w[2^(d+1)*i]?=some a) (u : r<12)
    (j : Int) (l : 0≤j) (m : j<40) :
    let z := point d (2^(d+1)*i) r
    run (board true d w) (stop d) (z+j-stop d)=
      run (board false d w) (stop d) (z+j-stop d) := by
  have g (p : Bool) :
      view (board p d w) (stop d) (point d (2^(d+1)*i) r+j)=
        digit (state (raw a r) (phase (2*d+2))) j := by
    rw [← pristine d (2*d+2) (raw a r) (enable p r) (gate d (2^(d+1)*i)) (by omega) j l m]
    unfold stop
    apply cone
    intro k s t
    rw [slot (d:=d) v u _ (by unfold stop clock at *;omega) (by omega),field,
      if_pos (selected d i).1]
  exact (g true).trans (g false).symm

/-- Same physical slot and timing. The longer program adds an extra
high to both banks exactly on a one, provided the slot is retained. -/
theorem choice (v : w[2^(d+1)*i]?=some a) (o : i%2=1) (p : Bool) :
    let x := board p d w
    let z := point d (2^(d+1)*i) 3
    observe x z (stop d+20)=write a p ∧
    observe x z (stop d+40)=result a p true := by
  have g := (slot (d:=d) (p:=p) (r:=3) v (by decide)).final
  rw [decide_eq_true (selected d i).1,(selected d i).2,decide_eq_true o,
    Bool.and_true,show raw a 3=a by cases a <;> rfl,
    show enable p 3=p by simp [enable]] at g
  exact g

end Rule30.TrackFork
