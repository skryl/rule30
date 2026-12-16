import Rule30.DrumPitchLogicCompiler

/-! Pitch timing with a computed write. The door reads the two physical
cells. The remaining four blocks of the first group split the lamp by
the rear bit. Repeating groups retain the packet. The final ten quiet
blocks update both lanes and leave all later commands intact. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic
open DrumMirror.Rail (Held)
open Penta
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def opening : Ops := [8,8,11,16]
def live : Ops := [10,11,17,8,16]
def dark : Ops := [2,3,12,2,2]

def loop (group : Ops) : Nat → Ops
  | 0 => []
  | n+1 => group ++ loop group n

def lights (R : Nat) := opening ++ loop live (3*R-1)
def quiet (R : Nat) (f : Update) := loop dark (R-2) ++ compile f
def body (R : Nat) (f : Update) := codes (lights R) ++ codes (quiet R f)
def slot (R : Nat) (f : Update) := cmd 0 ++ body R f

theorem gates : ∀u, cmd 0=Socket.seq (beginAt u) ∧
    verify u (fullState u) 1 opening (readyState u)=true ∧
    verify u (fullState u) 0 live (fullState u)=true ∧
    verify 0 (fullState u) 0 dark (fullState u)=true := by decide +kernel

variable {p q : Ops} {s t w : Label} {k : Nat} {u : Data}

theorem concat (a : verify u t k p s=true)
    (b : verify u w (k+p.length) q t=true) :
    verify u w k (p++q) s=true := by
  induction p generalizing k s with
  | nil =>
    rw [verify,decide_eq_true_eq] at a
    subst s
    exact b
  | cons i p ih =>
    rw [verify,Bool.and_eq_true] at a
    rw [List.cons_append,verify,Bool.and_eq_true]
    rw [List.length_cons,show k+(p.length+1)=k+1+p.length by omega] at b
    exact ⟨a.1,ih a.2 b⟩

theorem periodicCheck (a : verify u t k p s=true) :
    verify u t (5+k) p s=true := by
  induction p generalizing k s with
  | nil => exact a
  | cons i p ih =>
    rw [verify,Bool.and_eq_true] at a
    rw [verify,Bool.and_eq_true,(shiftFive u k).1,(shiftFive u k).2,Nat.add_assoc]
    exact ⟨a.1,ih a.2⟩

theorem repeatCheck (a : verify u s 0 p s=true) (l : p.length=5) (n : Nat) :
    verify u s 0 (loop p n) s=true := by
  induction n with
  | zero => simp [loop,verify]
  | succ n ih =>
    rw [loop]
    apply concat a
    rw [l]
    exact periodicCheck ih

theorem loopLength (l : p.length=5) (n : Nat) : (loop p n).length=5*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop,List.length_append,l,ih]; omega

theorem capture (R : Nat) (u : Data) :
    verify u (fullState u) 1 (lights R) (readyState u)=true :=
  concat (gates u).2.1 (periodicCheck (repeatCheck (gates u).2.2.1 rfl _))

theorem close (R : Nat) (f : Update) (u : Data) :
    verify 0 (entryState (f u)) 0 (quiet R f) (fullState u)=true := by
  unfold quiet
  generalize R-2=n
  induction n with
  | zero => exact lookup f u
  | succ n ih =>
    rw [loop,List.append_assoc]
    exact concat (gates u).2.2.2 (periodicCheck ih)

variable {R : Nat} {f : Update} {x : Row} {ys : List Nat}

theorem durations (h : 2≤R) (f : Update) :
    (lights R).length=15*R-1 ∧ (quiet R f).length=5*R := by
  rw [lights,quiet,List.length_append,List.length_append,
    loopLength (p:=live) rfl,loopLength (p:=dark) rfl,cost,
    show opening.length=4 by rfl]
  omega

theorem slotLength (h : 2≤R) (f : Update) : (slot R f).length=3*(20*R) := by
  rw [slot,body,List.length_append,List.length_append,size,length,length,
    (durations h f).1,(durations h f).2]
  omega

def Ready (x : Row) (ys : List Nat) (R : Nat) (f : Update) (u : Data) :=
  Door x (body R f++ys) u

theorem enter (a : Held x (slot R f++ys) 20 (entry u)) :
    Ready (film x) ys R f u ∧ film x 4=status u := by
  rw [slot,List.append_assoc,(gates u).1] at a
  exact openGate (u:=u) a

/-- Index zero is the receipt. All subsequent pins are low. Only the
two Pitch lamp columns are constrained, including the quiet suffix. -/
def Signals (x : Row) (R : Nat) (u : Data) :=
  ∀ i, i<20*R → Tern.pin x i=(decide (i=0) && front u) ∧
    (watched i=true → Tern.lamp x i=(decide (i<15*R) && value u i))

theorem runSlot (h : 2≤R) (a : Ready x ys R f u) :
    Held (stepBy (release x) (20*R-1)) ys 20 (entry (f u)) ∧ Signals x R u := by
  have b := Door.release a
  rw [body,List.append_assoc,← (packet u).2] at b
  obtain ⟨c,d⟩ := execute b (capture R u)
  obtain ⟨e,g⟩ := execute c (close R f u)
  rw [(durations h f).1,(durations h f).2,← stepBy_add,
    show 15*R-1+5*R=20*R-1 by omega,(packet _).1] at e
  rw [(durations h f).1] at d
  rw [(durations h f).1,(durations h f).2] at g
  refine ⟨e,?_⟩
  intro i l
  by_cases z : i=0
  · subst i
    exact ⟨by rw [Tern.pin,zero]; exact (Door.pins a).1,by intro w; contradiction⟩
  rw [decide_eq_false z,Bool.false_and]
  by_cases early : i<15*R
  · have v := d (i-1) (by omega)
    rw [Tern.pin,← atLamp,← place,aligned,show 1+(i-1)=i by omega] at v
    rw [decide_eq_true early,Bool.true_and,Tern.pin,← atLamp]
    exact v
  have v := g (i-15*R) (by omega)
  rw [Tern.pin,← atLamp,← place,← stepBy_add,aligned,
    show 1+(15*R-1+(i-15*R))=i by omega] at v
  rw [decide_eq_false early,Bool.false_and,Tern.pin,← atLamp]
  refine ⟨v.1,fun w => v.2 ?_⟩
  simp only [watched,decide_eq_true_eq] at w ⊢
  omega

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic
