import Rule30.DrumPitchLogicIntakeForestDates

/-! A common triple-emission slot followed by arbitrary waits.
The final quiet delivery selects hold or rotation. No command
depends on either input bit. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Forest
open DrumMirror.Rail (Held)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def count (p : Delay.Schedule) : Nat → Nat
  | 0 => 0
  | j+1 => if p.live j then count p j+1 else count p j

def pending (p : Delay.Schedule) (j : Nat) := exchange (count p j-1)
def register (p : Delay.Schedule) (j : Nat) (u : Data) := value u (count p j)
def visible (p : Delay.Schedule) (j : Nat) (u : Data) :=
  Delay.visible (p.live j) (register p j u)
def label (live r : Bool) (u : Data) :=
  if live then entryState u else fullState (if r then Relay.hidden u else u)
def path (live next r : Bool) :=
  if live then Tree.launch else if r then Relay.path false next else Delay.path false next
def program (p : Delay.Schedule) : Supply.Script :=
  fun j => codes (path (p.live j) (p.live (j+1)) (pending p j))

theorem length (a b r : Bool) : (path a b r).length=54 := by
  rw [path]
  split
  · exact Tree.size
  split
  · exact Relay.size false b
  exact Delay.size false b

theorem positive (p : Delay.Schedule) (i : Nat) : 0<(program p i).length := by
  rw [program,Logic.length,length];decide

theorem step (p : Delay.Schedule) (j : Nat) (u : Data) :
    pending p (j+1)=(if p.live j then exchange (count p j) else pending p j) ∧
    register p (j+1) u=(if p.live j then advance (exchange (count p j)) (register p j u)
      else register p j u) := by
  unfold pending register
  rw [count]
  cases p.live j <;> exact ⟨rfl,rfl⟩

theorem phase (p : Delay.Schedule) (j : Nat) (u : Data) :
    rear (visible p (j+1) u)=xor (rear (visible p j u)) (front (visible p j u)) := by
  simp only [visible,(Delay.values _ _).2.2.2,(Delay.values _ _).2.2.1]
  rw [(step p j u).2]
  cases p.live j
  · simp
  exact (actions _ _).2.1

private theorem quiet {y : Row} {u : Data} (h : Delay.Display y (Delay.visible false u)) :
    Tree.Display y (Delay.visible false u) := by
  obtain ⟨b,q,k,t⟩ := h
  refine ⟨b,q,k,?_⟩
  intro i hi
  have dark : ∀u,∀r : Fin 9,
      Radix.output Delay.card (Delay.visible false u) r.val=
        (front (Delay.visible false u) && (r.val%3==2)) ∧
      Radix.flag Delay.card (Delay.visible false u) r.val=false := by decide
  have e := dark u ⟨i,hi⟩
  exact ⟨(t i hi).1.trans e.1,(t i hi).2.trans e.2⟩

theorem storedLabel (r : Bool) (u : Data) :
    label false r (advance r u)=fullState (Delay.advance true u) := by
  rw [label,if_neg (by decide),(actions _ _).2.2]

variable {x : Row} {u : Data} {ys : List Nat}

theorem runSlot {a b r : Bool} (n : Nat) (l : (a && b)=false)
    (h : Held x (codes (path a b r)++ys) 20 (word (label a r u))) :
    Held (stepBy x 54) ys 20
      (word (label b (if a then exchange n else r) (if a then advance (exchange n) u else u))) ∧
      Tree.Display (film x) (Delay.visible a u) := by
  cases a with
  | true =>
    rw [Bool.true_and] at l
    subst b
    rw [if_pos rfl,if_pos rfl,storedLabel,(by decide : ∀u,Delay.visible true u=u)]
    exact Tree.runSlot (u:=u) h
  | false =>
    rw [if_neg (by decide),if_neg (by decide)]
    cases r with
    | false =>
      have z := Delay.runSlot (x:=x) (u:=u) (ys:=ys) (a:=false) (b:=b) rfl h
      rw [(by decide : ∀u,Delay.advance false u=u)] at z
      exact ⟨z.1,quiet z.2⟩
    | true =>
      have z := Relay.runSlot (x:=x) (u:=u) (ys:=ys) (a:=false) (b:=b) rfl h
      exact ⟨z.1,quiet z.2⟩

def Loaded (p : Delay.Schedule) (j : Nat) (x : Row) (u : Data) :=
  ∀m,Held x (Supply.tape (program p) j m) 20
    (word (label (p.live j) (pending p j) (register p j u)))

variable {p : Delay.Schedule} {j : Nat}

theorem Loaded.next (h : Loaded p j x u) :
    Loaded p (j+1) (stepBy x 54) u ∧ Tree.Display (film x) (visible p j u) := by
  have z (m : Nat) := runSlot (x:=x) (ys:=Supply.tape (program p) (j+1) m)
    (u:=register p j u) (r:=pending p j) (count p j) (p.spaced j) (h (m+1))
  refine ⟨?_,(z 0).2⟩
  intro m
  rw [(step p j u).1,(step p j u).2]
  exact (z m).1

theorem Loaded.later (h : Loaded p j x u) (n : Nat) :
    Loaded p (j+n) (stepBy x (54*n)) u := by
  induction n with
  | zero => rw [Nat.mul_zero,stepBy_zero];exact h
  | succ n ih => rw [Nat.mul_succ,stepBy_add];exact ih.next.1

theorem Loaded.west (h : Loaded p j x u) (i : Int) (hi : i<0) :
    x i=Supply.west (program p) j i :=
  (h (-i).toNat).tape i (by have z := Supply.enough _ (positive p) j (-i).toNat;omega) hi

def edited (n : Nat) (u : Data) (v : Bool) := unwind n (Delay.patch (value u n) v)

theorem Loaded.write (h : Loaded p j x u) (on : p.live j=true) (t : Fin 3) (v : Bool) :
    Penta.Tern.lamp (film x) (Tree.block t)=front (register p j u) ∧
      Loaded p (j+1) (stepBy (Tree.revised x t v) (53-Tree.block t)) (edited (count p j) u v) := by
  have b := p.spaced j
  rw [on,Bool.true_and] at b
  have z (m : Nat) := Tree.insert (x:=x) (u:=register p j u)
    (ys:=Supply.tape (program p) (j+1) m) (by
      have e := h (m+1)
      rw [Supply.tape,program,on] at e
      exact e) t v
  refine ⟨(z 0).1,?_⟩
  intro m
  rw [b,(step p j u).1,(step p j (edited (count p j) u v)).2,on,if_pos rfl,if_pos rfl,storedLabel,register,edited,restored]
  exact (z m).2

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Forest
