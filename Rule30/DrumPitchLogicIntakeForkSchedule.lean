import Rule30.DrumPitchLogicIntakeForkContact

/-! On an arbitrary spaced schedule, every candidate slot has the
ordinary choose-card observations. The slot positions and commands
do not depend on the selected history. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Fork
open DrumMirror.Rail (Held)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def mode (p : Delay.Schedule) : Nat → Mode
  | 0 => 0
  | j+1 => if p.live j then turn (mode p j) else mode p j

def register (p : Delay.Schedule) (j : Nat) (a : Bool) := pair (mode p j) a
def visible (p : Delay.Schedule) (j : Nat) (a : Bool) :=
  Delay.visible (p.live j) (register p j a)
def program (p : Delay.Schedule) : Supply.Script :=
  fun j => if p.live j then codes (serve (mode p j)) else codes (Delay.path false (p.live (j+1)))
def Loaded (p : Delay.Schedule) (j : Nat) (x : Row) (a : Bool) :=
  ∀m,Held x (Supply.tape (program p) j m) 20
    (word (Delay.label (p.live j) (register p j a)))

theorem positive (p : Delay.Schedule) (j : Nat) : 0<(program p j).length := by
  rw [program]
  split
  · rw [Logic.length,length];decide
  rw [Logic.length,Delay.size];decide

theorem phase (p : Delay.Schedule) (j : Nat) (a : Bool) :
    rear (visible p (j+1) a)=xor (rear (visible p j a)) (front (visible p j a)) := by
  simp only [visible,(Delay.values _ _).2.2.2,(Delay.values _ _).2.2.1,register,mode]
  cases p.live j
  · simp
  simp [facts]

variable {p : Delay.Schedule} {j : Nat} {x : Row} {a w : Bool}

theorem Loaded.next (h : Loaded p j x a) :
    Loaded p (j+1) (stepBy x 54) a ∧ Display (film x) (visible p j a) := by
  cases on : p.live j with
  | false =>
    have z (m : Nat) := Delay.runSlot (x:=x) (u:=register p j a) (a:=false) (b:=p.live (j+1))
      (ys:=Supply.tape (program p) (j+1) m) rfl (by
        have e := h (m+1)
        rw [Supply.tape,program,on] at e
        exact e)
    refine ⟨?_,?_⟩
    · intro m
      rw [register,mode,on,if_neg (by decide)]
      have r := (z m).1
      rw [(by decide : ∀u,Delay.advance false u=u)] at r
      exact r
    rw [visible,on]
    obtain ⟨b,q,k,t⟩ := (z 0).2
    refine ⟨b,q,k,?_⟩
    intro i hi
    have dark : ∀u,∀r : Fin 9,
        Radix.output Delay.card (Delay.visible false u) r.val=
          Radix.output card (Delay.visible false u) r.val ∧
        Radix.flag Delay.card (Delay.visible false u) r.val=false := by decide
    have e := dark (register p j a) ⟨i,hi⟩
    exact ⟨(t i hi).1.trans e.1,(t i hi).2.trans e.2⟩
  | true =>
    have b := p.spaced j
    rw [on,Bool.true_and] at b
    have z (m : Nat) := runSlot (x:=x) (m:=mode p j) (a:=a)
      (ys:=Supply.tape (program p) (j+1) m) (by
        have e := h (m+1)
        rw [Supply.tape,program,on] at e
        exact e)
    refine ⟨?_,?_⟩
    · intro m
      rw [register,mode,on,b]
      exact (z m).1
    rw [visible,on,(by decide : ∀u,Delay.visible true u=u)]
    exact (z 0).2

theorem Loaded.later (h : Loaded p j x a) (n : Nat) :
    Loaded p (j+n) (stepBy x (54*n)) a := by
  induction n with
  | zero => rw [Nat.mul_zero,stepBy_zero];exact h
  | succ n ih => rw [Nat.mul_succ,stepBy_add];exact ih.next.1

theorem Loaded.west (h : Loaded p j x a) (i : Int) (hi : i<0) :
    x i=Supply.west (program p) j i :=
  (h (-i).toNat).tape i (by have z := Supply.enough _ (positive p) j (-i).toNat;omega) hi

theorem Loaded.write (h : Loaded p j x a) (on : p.live j=true)
    (allowed : active (mode p j) w=true) (v : Bool) :
    Penta.Tern.lamp (film x) (block (mode p j) w)=(a==w) ∧
      Loaded p (j+1) (stepBy (revised x (mode p j) w v) (53-block (mode p j) w)) (select w v) := by
  have b := p.spaced j
  rw [on,Bool.true_and] at b
  have z (m : Nat) := insert (x:=x) (a:=a) (ys:=Supply.tape (program p) (j+1) m) (by
    have t := h (m+1)
    rw [Supply.tape,program,on] at t
    exact t) allowed v
  refine ⟨(z 0).1,?_⟩
  intro m
  rw [register,mode,on,b]
  exact (z m).2

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Fork
