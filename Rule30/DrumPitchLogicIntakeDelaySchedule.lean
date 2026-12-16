import Rule30.DrumPitchLogicIntakeDelayContact

/-! An arbitrary schedule with at least one quiet slot between
receipts. The program depends on the schedule alone. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Delay
open DrumMirror.Rail (Held)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

structure Schedule where
  live : Nat → Bool
  first : live 0=true
  spaced : ∀i,(live i && live (i+1))=false

def program (p : Schedule) : Supply.Script :=
  fun j => codes (path (p.live j) (p.live (j+1)))

theorem positive (p : Schedule) (j : Nat) : 0<(program p j).length := by
  rw [program,Logic.length,size];decide

def Loaded (p : Schedule) (j : Nat) (x : Row) (u : Data) :=
  ∀m,Held x (Supply.tape (program p) j m) 20 (word (label (p.live j) u))

def state (p : Schedule) (j : Nat) (u : Data) : Nat → Data
  | 0 => u
  | n+1 => advance (p.live (j+n)) (state p j u n)

theorem values : ∀a u,
    front (advance a u)=front u ∧ rear (advance a u)=xor (rear u) (a && front u) ∧
    front (visible a u)=(a && front u) ∧ rear (visible a u)=rear u := by decide

theorem phaseChange : ∀u v,front (sent u v)=v ∧ rear (sent u v)=xor (rear u) v := by decide

variable {p : Schedule} {j : Nat} {x : Row} {u : Data}

theorem front_state (p : Schedule) (j : Nat) (u : Data) (n : Nat) :
    front (state p j u n)=front u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [state,(values _ _).1,ih]

theorem quiet_state {n : Nat} (h : ∀i,i<n → p.live (j+i)=false) :
    state p j u n=u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state,ih (fun i l => h i (by omega)),h n (by omega),(by decide : ∀u,advance false u=u)]

theorem Loaded.next (h : Loaded p j x u) :
    Loaded p (j+1) (stepBy x 54) (advance (p.live j) u) ∧ Display (film x) (visible (p.live j) u) := by
  have e (m : Nat) := runSlot (x:=x) (u:=u) (ys:=Supply.tape (program p) (j+1) m)
    (p.spaced j) (h (m+1))
  exact ⟨fun m => (e m).1,(e 0).2⟩

theorem Loaded.later (h : Loaded p j x u) (n : Nat) :
    Loaded p (j+n) (stepBy x (54*n)) (state p j u n) := by
  induction n with
  | zero => rw [Nat.mul_zero,stepBy_zero];exact h
  | succ n ih => rw [Nat.mul_succ,stepBy_add,state];exact ih.next.1

theorem Loaded.west (h : Loaded p j x u) (i : Int) (hi : i<0) :
    x i=Supply.west (program p) j i :=
  (h (-i).toNat).tape i (by have z := Supply.enough _ (positive p) j (-i).toNat;omega) hi

def revised (x : Row) (v : Bool) := Return.assign (Penta.Tern.frame (film x) 50) v

theorem Loaded.write (h : Loaded p j x u) (a : p.live j=true) (v : Bool) :
    Penta.Tern.lamp (film x) 50=front u ∧
      Loaded p (j+1) (stepBy (revised x v) 3) (sent u v) := by
  have b := p.spaced j
  rw [a,Bool.true_and] at b
  have z (m : Nat) :
      Held x (codes launch++Supply.tape (program p) (j+1) m) 20 (word (entryState u)) := by
    have e := h (m+1)
    rw [Supply.tape,program,a] at e
    exact e
  refine ⟨(insert (z 0) v).1,?_⟩
  intro m
  rw [b]
  exact (insert (z m) v).2

theorem Loaded.arrival (h : Loaded p j x u) (a : p.live j=true) (v : Bool)
    (n : Nat) (dark : ∀i,i<n → p.live (j+1+i)=false) (on : p.live (j+1+n)=true) :
    let y := film (stepBy (revised x v) (3+54*n))
    y (-1)=v ∧ y 2=xor (rear u) v ∧ Penta.Tern.lamp y 50=v := by
  have r := ((h.write a v).2.later n)
  rw [←stepBy_add,quiet_state dark] at r
  have d := r.next.2
  have f := (r.write on v).1
  rw [on,(by decide : ∀u,visible true u=u)] at d
  exact ⟨d.1.trans (phaseChange u v).1,d.2.1.trans (phaseChange u v).2,f.trans (phaseChange u v).1⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Delay
