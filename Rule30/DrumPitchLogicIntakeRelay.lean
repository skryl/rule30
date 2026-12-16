import Rule30.DrumPitchLogicIntakeDelayAffine

/-! Interleaving two independent streams with their parity bit.
The active stop card and every long wait are unchanged. A new
delivery tail exposes the previous phase as the next data
bit. The front at consecutive receipts is b, q, b XOR q, b, ...
and the visible phase still updates by XOR on every slot. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Relay
open DrumMirror.Rail (Held)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

def rotate (u : Data) := mk (rear u) (xor (rear u) (front u))
def hidden (u : Data) := mk (xor (front u) (rear u)) (rear u)
def label (live : Bool) (u : Data) := if live then entryState u else fullState (hidden u)
def advance (live : Bool) (u : Data) := if live then rotate u else u
def deliver : Ops := List.replicate 46 2++[10,8,2,3,2,2,10,17]
def path (live next : Bool) := if live then Delay.launch else if next then deliver else Delay.waitSlot

theorem cycle : ∀u,rotate (rotate (rotate u))=u := by decide

theorem values : ∀a u,
    front (advance a u)=(if a then rear u else front u) ∧
    rear (advance a u)=xor (rear u) (a && front u) ∧
    front (Delay.visible a u)=(a && front u) ∧ rear (Delay.visible a u)=rear u := by decide

theorem size : ∀a b,(path a b).length=54 := by decide +kernel

theorem verified : ∀a b u,(a && b)=false →
    Delay.valid (Delay.visible a u) (label b (advance a u)) 0 (path a b) (label a u)=true := by
  decide +kernel

private def key (a : Bool) (u : Data) : Socket.Idx :=
  if a then beginAt u else [17,2,12,7][(hidden u).val]!

private theorem first : ∀a b u,
    codes (path a b)=Socket.seq (key a u)++codes ((path a b).drop 1) ∧
    word (label a u)=(Socket.spec (key a u)).input ∧ 30<(Socket.spec (key a u)).n ∧
    (Socket.early (key a u)).testBit 30=rear u := by decide +kernel

variable {x : Row} {ys : List Nat} {u : Data}

theorem runSlot {a b : Bool} (l : (a && b)=false)
    (h : Held x (codes (path a b)++ys) 20 (word (label a u))) :
    Held (stepBy x 54) ys 20 (word (label b (advance a u))) ∧
      Delay.Display (film x) (Delay.visible a u) := by
  have z := Delay.runOps h (verified a b u l)
  rw [size] at z
  have pin := (z.2 0 (by decide)).1
  rw [Penta.Tern.pin,zero] at pin
  obtain ⟨v,w,t,e⟩ := first a b u
  rw [v,List.append_assoc,w] at h
  have back : film x 2=rear u := ((Socket.short h) 30 t).symm.trans e
  refine ⟨z.1,pin,back.trans (values a u).2.2.2.symm,?_,?_⟩
  · intro i hi r
    have f := (z.2 i r).1
    simpa [show (i==0)=false from beq_eq_false_iff_ne.mpr (by omega)] using f
  intro k hk
  have f := Delay.samples (Delay.visible a u) ⟨k,hk⟩
  have lamp (i : Nat) (small : i<54) (watched : watch i=true) :
      Penta.Tern.lamp (film x) i=Delay.high (Delay.visible a u) i := by
    simpa only [Nat.zero_add] using (z.2 i small).2 (by rw [Nat.zero_add];exact watched)
  exact ⟨(lamp _ (by omega) (by unfold watch;simp)).trans f.1,
    (lamp _ (by omega) (by unfold watch;simp)).trans f.2⟩

def program (p : Delay.Schedule) : Supply.Script :=
  fun j => codes (path (p.live j) (p.live (j+1)))

theorem positive (p : Delay.Schedule) (j : Nat) : 0<(program p j).length := by
  rw [program,Logic.length,size];decide

def Loaded (p : Delay.Schedule) (j : Nat) (x : Row) (u : Data) :=
  ∀m,Held x (Supply.tape (program p) j m) 20 (word (label (p.live j) u))

def state (p : Delay.Schedule) (j : Nat) (u : Data) : Nat → Data
  | 0 => u
  | n+1 => advance (p.live (j+n)) (state p j u n)

variable {p : Delay.Schedule} {j : Nat}

theorem quiet_state {n : Nat} (h : ∀i,i<n → p.live (j+i)=false) :
    state p j u n=u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [state,ih (fun i l => h i (by omega)),h n (by omega)];rfl

theorem Loaded.next (h : Loaded p j x u) :
    Loaded p (j+1) (stepBy x 54) (advance (p.live j) u) ∧ Delay.Display (film x) (Delay.visible (p.live j) u) := by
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

theorem Loaded.write (h : Loaded p j x u) (a : p.live j=true) (v : Bool) :
    Penta.Tern.lamp (film x) 50=front u ∧
      Loaded p (j+1) (stepBy (Delay.revised x v) 3) (rotate (Delay.patch u v)) := by
  have b := p.spaced j
  rw [a,Bool.true_and] at b
  have z (m : Nat) :
      Held x (codes Delay.launch++Supply.tape (program p) (j+1) m) 20 (word (entryState u)) := by
    have e := h (m+1)
    rw [Supply.tape,program,a] at e
    exact e
  refine ⟨(Delay.insert (z 0) v).1,?_⟩
  intro m
  rw [b,label,if_neg (by decide),(by decide : ∀w y,hidden (rotate (Delay.patch w y))=Delay.sent w y) u v]
  exact (Delay.insert (z m) v).2

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Relay
