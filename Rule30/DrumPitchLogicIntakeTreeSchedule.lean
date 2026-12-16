import Rule30.DrumPitchLogicIntakeTreeContact

/-! A shared bit is retained across arbitrarily many intervening
visits. Each live slot emits it three times and updates the visible
phase by XOR. Any single outlet write substitutes a new shared bit. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Tree
open DrumMirror.Rail (Held)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def line (live next : Bool) := if live then launch else Delay.path false next
def program (p : Delay.Schedule) : Supply.Script :=
  fun i => codes (line (p.live i) (p.live (i+1)))

theorem length (a b : Bool) : (line a b).length=54 := by
  cases a
  · exact Delay.size false b
  exact size

theorem positive (p : Delay.Schedule) (i : Nat) : 0<(program p i).length := by
  rw [program,Logic.length,length];decide

def Loaded (p : Delay.Schedule) (j : Nat) (x : Row) (u : Data) :=
  ∀m,Held x (Supply.tape (program p) j m) 20 (word (Delay.label (p.live j) u))

variable {p : Delay.Schedule} {j : Nat} {x : Row} {u : Data}

theorem Loaded.next (h : Loaded p j x u) :
    Loaded p (j+1) (stepBy x 54) (Delay.advance (p.live j) u) ∧
    Display (film x) (Delay.visible (p.live j) u) := by
  cases on : p.live j with
  | false =>
    have z (m : Nat) := Delay.runSlot (x:=x) (u:=u) (a:=false) (b:=p.live (j+1))
      (ys:=Supply.tape (program p) (j+1) m) rfl (by
        have e := h (m+1)
        rw [Supply.tape,program,on] at e
        exact e)
    refine ⟨fun m => (z m).1,?_⟩
    obtain ⟨b,q,k,t⟩ := (z 0).2
    refine ⟨b,q,k,?_⟩
    intro i hi
    have dark : ∀u,∀r : Fin 9,
        Radix.output Delay.card (Delay.visible false u) r.val=
          (front (Delay.visible false u) && (r.val%3==2)) ∧
        Radix.flag Delay.card (Delay.visible false u) r.val=false := by decide
    have e := dark u ⟨i,hi⟩
    exact ⟨(t i hi).1.trans e.1,(t i hi).2.trans e.2⟩
  | true =>
    have b := p.spaced j
    rw [on,Bool.true_and] at b
    have z (m : Nat) := runSlot (x:=x) (u:=u) (ys:=Supply.tape (program p) (j+1) m) (by
      have e := h (m+1)
      rw [Supply.tape,program,on] at e
      exact e)
    rw [(by decide : ∀u,Delay.visible true u=u)]
    refine ⟨?_,(z 0).2⟩
    intro m
    rw [b]
    exact (z m).1

theorem Loaded.later (h : Loaded p j x u) (n : Nat) :
    Loaded p (j+n) (stepBy x (54*n)) (Delay.state p j u n) := by
  induction n with
  | zero => rw [Nat.mul_zero,stepBy_zero];exact h
  | succ n ih => rw [Nat.mul_succ,stepBy_add,Delay.state];exact ih.next.1

theorem Loaded.west (h : Loaded p j x u) (i : Int) (hi : i<0) :
    x i=Supply.west (program p) j i :=
  (h (-i).toNat).tape i (by have z := Supply.enough _ (positive p) j (-i).toNat;omega) hi

theorem Loaded.write (h : Loaded p j x u) (on : p.live j=true) (t : Fin 3) (v : Bool) :
    Penta.Tern.lamp (film x) (block t)=front u ∧
      Loaded p (j+1) (stepBy (revised x t v) (53-block t)) (Delay.sent u v) := by
  have b := p.spaced j
  rw [on,Bool.true_and] at b
  have z (m : Nat) := insert (x:=x) (u:=u) (ys:=Supply.tape (program p) (j+1) m) (by
    have e := h (m+1)
    rw [Supply.tape,program,on] at e
    exact e) t v
  refine ⟨(z 0).1,?_⟩
  intro m
  rw [b]
  exact (z m).2

theorem Loaded.arrival (h : Loaded p j x u) (on : p.live j=true)
    (t : Fin 3) (v : Bool) (i : Nat) (l : j<i) (live : p.live i=true) :
    let y := film (stepBy (revised x t v) (53-block t+54*(i-j-1)))
    y (-1)=v ∧ ∀s : Fin 3,Penta.Tern.lamp y (block s)=v := by
  have r := (h.write on t v).2.later (i-j-1)
  rw [←stepBy_add,show j+1+(i-j-1)=i by omega] at r
  have d := r.next.2.1
  rw [live,(by decide : ∀a,Delay.visible true a=a),Delay.front_state,
    (Delay.phaseChange _ _).1] at d
  refine ⟨d,?_⟩
  intro s
  exact (r.write live s v).1.trans ((Delay.front_state _ _ _ _).trans (Delay.phaseChange u v).1)

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Tree
