import Rule30.DrumPitchLogicIntakeEcho

/-! The last data lamp of a particular nine-way card controls its
returned rear bit. Assigning that one lamp either value returns the
chosen value, preserves all unread commands and leaves a full entry
packet for the next stage. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Return
open DrumMirror.Rail (Held)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def card : Radix.Card := ⟨3,true,2⟩
def cycle := (Stage.nine card).append (Stage.logic 2 (by decide) Echo.copy)
def plan : Stage.Plan := fun _ => cycle

private def valid (t : Label) : Ops → Label → Bool
  | [],s => decide (s=t)
  | q::qs,s => (link q s).ok && valid t qs (link q s).next

private theorem walk {x : Row} {ys : List Nat} {s t : Label} {qs : Ops}
    (h : Held x (codes qs++ys) 20 (word s)) (v : valid t qs s=true) :
    Held (stepBy x qs.length) ys 20 (word t) := by
  induction qs generalizing x s with
  | nil =>
    rw [valid,decide_eq_true_eq] at v
    subst s
    rw [List.length_nil,stepBy_zero]
    exact h
  | cons q qs ih =>
    rw [valid,Bool.and_eq_true] at v
    rw [codes,List.append_assoc] at h
    rw [List.length_cons,show qs.length+1=1+qs.length by omega,stepBy_add]
    exact ih (arc h v.1).1 v.2

private def headOps : Ops := 0::(Radix.ops card).take 49
private def tailOps : Ops := [2,7,0]
private def before (b : Bool) : Label := if b then 4 else 3
private def after (b : Bool) : Label := if b then 0 else 4

private theorem cuts : ∀b,
    Radix.slot card=codes headOps++(Socket.seq (outAt (Echo.emit b))++codes tailOps) ∧
    headOps.length=50 ∧ valid (before b) headOps (entryState (Echo.emit b))=true ∧
    word (before b)=(Socket.spec (outAt (Echo.emit b))).input ∧
    front (Echo.emit b)=b ∧ inside (Echo.emit b)=word (after b) ∧
    valid (entryState (mk false b)) tailOps (after b)=true := by decide +kernel

/-- Give the sampled lamp at site −1 a specified value and run to
the following normalized block boundary. -/
def assign (y : Row) (v : Bool) :=
  DrumMirror.Rail.shift (run (EdgeTrain.put (run y 8) (-1) v) 14) 25

variable {x : Row} {ys : List Nat} {b : Bool}

private theorem contact
    (h : Held x (Socket.seq (outAt (Echo.emit b))++ys) 20 (Socket.spec (outAt (Echo.emit b))).input)
    (v : Bool) :
    read (film x)=b ∧ Held (assign (film x) v) ys 20 (inside (Echo.emit v)) := by
  have high := ((Socket.contacts h).2.trans (Socket.lights (Echo.emit b)).1).trans (cuts b).2.2.2.2.1
  refine ⟨high,?_⟩
  by_cases e : v=b
  · subst v
    have f : EdgeTrain.put (run (film x) 8) (-1) b=run (film x) 8 := by
      funext i
      rw [EdgeTrain.put]
      split
      · subst i;exact high.symm
      rfl
    rw [assign,f,←run_add,show 8+14=22 by decide]
    change Held (release (film x)) ys 20 (inside (Echo.emit b))
    rw [toRelease]
    exact Socket.nextBlock h
  have l : v=(!b) := by cases v <;> cases b <;> first | rfl | contradiction
  have f : EdgeTrain.put (run (film x) 8) (-1) v=Recurrent.toggle (run (film x) 8) (-1) := by
    funext i
    rw [EdgeTrain.put,Recurrent.toggle]
    split
    · subst i;exact l.trans (congrArg Bool.not high.symm)
    rfl
  have t := Socket.switch (u:=Echo.emit b) h
  rw [show invert (Echo.emit b)=Echo.emit v by rw [l];cases b <;> rfl] at t
  rw [assign,f]
  exact t

theorem cardReturn (h : Held x (Radix.slot card++ys) 20 (entry (Echo.emit b))) (v : Bool) :
    Penta.Tern.lamp (film x) 50=b ∧
      Held (stepBy (assign (Penta.Tern.frame (film x) 50) v) 3) ys 20 (entry (mk false v)) := by
  obtain ⟨layout,len,ok,arrival,_⟩ := cuts b
  rw [layout,List.append_assoc,List.append_assoc,←(Logic.packet (Echo.emit b)).1] at h
  have p := walk h ok
  rw [len,arrival] at p
  obtain ⟨lit,t⟩ := contact (b:=b) p v
  have e := (cuts v).2.2.2.2.2
  rw [e.1] at t
  have r := walk t e.2
  rw [place,atLamp] at lit
  rw [place,(Logic.packet _).1] at r
  exact ⟨lit,r⟩

theorem returned (h : Held x (cycle.commands++ys) 20 (entry (Echo.emit b))) (v : Bool) :
    let z := assign (Penta.Tern.frame (film x) 50) v
    Penta.Tern.lamp (film x) 50=b ∧ film (stepBy z 3) 2=v ∧
      Held (stepBy z 43) ys 20 (entry (Echo.emit v)) := by
  change Held x ((Radix.slot card++slot 2 Echo.copy)++ys) 20 (entry (Echo.emit b)) at h
  rw [List.append_assoc] at h
  have r := cardReturn h v
  have w := (Stage.logic 2 (by decide) Echo.copy).execute (ys:=ys) (u:=mk false v) r.2
  have e : rear (mk false v)=v := by cases v <;> rfl
  have t := w.1
  rw [←stepBy_add] at t
  refine ⟨r.1,w.2.1.2.1.trans e,?_⟩
  have eq : (Stage.logic 2 (by decide) Echo.copy).result (stepBy (assign
      (Penta.Tern.frame (film x) 50) v) 3) (mk false v)=Echo.emit v := by cases v <;> rfl
  rw [eq] at t
  exact t

variable {j : Nat}

/-- A one-site write works at any visit, and another one may
follow because the very same invariant is restored. -/
theorem write (h : Stage.Stored plan j x (Echo.emit b)) (v : Bool) :
    let z := assign (Penta.Tern.frame (film x) 50) v
    Penta.Tern.lamp (film x) 50=b ∧ film (stepBy z 3) 2=v ∧
      Stage.Stored plan (j+1) (stepBy z 43) (Echo.emit v) := by
  have a (m : Nat) := returned (x:=x) (b:=b)
    (ys:=Supply.tape (Stage.source plan).script (j+1) m) (h (m+1)) v
  exact ⟨(a 0).1,(a 0).2.1,fun m => (a m).2.2⟩

theorem later (h : Stage.Stored plan j x (Echo.emit b)) (n : Nat) :
    Stage.Stored plan (j+n) (stepBy x (94*n)) (Echo.emit b) := by
  induction n with
  | zero => rw [Nat.mul_zero,stepBy_zero];exact h
  | succ n ih =>
    have z := ih.issue.1
    have e : ∀y,(plan (j+n)).result y (Echo.emit b)=Echo.emit b := by intro y;cases b <;> rfl
    rw [e,←stepBy_add] at z
    rw [Nat.mul_succ]
    exact z

theorem readings (h : Stage.Stored plan j x (Echo.emit b)) :
    film x (-1)=b ∧ Penta.Tern.lamp (film x) 50=b ∧ film (stepBy x 54) 2=b := by
  have p := h.issue.2
  have e : rear (Radix.result card (Echo.emit b))=b := by cases b <;> rfl
  exact ⟨p.1.1.trans (Echo.sent b).1,(write h b).1,p.2.2.1.2.1.trans e⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Return
