import Rule30.DrumPitchLogicSlot

/-! A selector built into the western commands. There is a data
sample every five blocks, including zeros, with no external mask.
The other lamp column is reserved for a report. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Selector
open DrumMirror.Rail (Held)
open Penta
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

abbrev Query := Option Bool
def test (u : Data) (r : Query) := front u && decide (r=some (rear u))
def stage (u : Data) : Label := [1,4,3,0][u.val]!

-- The door is followed by nine blocks. The two leading samples are zero.
def lead (alert : Bool) : Ops := if alert then [8,16,3,2] else [1,2,2,2]
def mid (alert : Bool) (u : Data) : Label :=
  (if alert then [4,1,3,2] else [4,3,1,2])[u.val]!
def settle (alert : Bool) : Ops := if alert then [2,3,12,8,12] else [3,2,2,3,12]
def send : Query → Ops
  | none => [2,2,2,3,12]
  | some false => [16,10,12,17,8]
  | some true => [4,9,10,2,3]
def exit : Ops := [2,2,2,2,2,2,3,2,3,2]
def report (alert : Bool) (u : Data) := alert && front u && !rear u
def lampCode (a b : Bool) : Data := if a then 3 else if b then 2 else 0

theorem leadOK : ∀a u,
    verify (lampCode (report a u) false) (mid a u) 1 (lead a) (readyState u)=true ∧
    verify 0 (stage u) 0 (settle a) (mid a u)=true := by
  decide +kernel

theorem sendOK : ∀r u,
    verify (lampCode false (test u r)) (stage u) 0 (send r) (stage u)=true := by
  rintro (_|(_|_)) <;> decide +kernel

theorem sendLength : ∀r,(send r).length=5 := by rintro (_|(_|_)) <;> rfl

theorem exitOK : ∀u, verify 0 (fullState u) 0 exit (stage u)=true := by decide +kernel

def train (q : Nat → Query) (j : Nat) : Nat → Ops
  | 0 => []
  | n+1 => send (q j) ++ train q (j+1) n

def finish (f : Update) := exit ++ compile f
def body (a : Bool) (q : Nat → Query) (n : Nat) (f : Update) :=
  codes (lead a) ++ codes (settle a) ++ codes (train q 2 n) ++ codes (finish f)
def slot (a : Bool) (q : Nat → Query) (n : Nat) (f : Update) :=
  cmd 0 ++ body a q n f

theorem trainLength (q : Nat → Query) (j n : Nat) : (train q j n).length=5*n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [train,List.length_append,ih,sendLength]; omega

theorem sizeSlot (a : Bool) (q : Nat → Query) (n : Nat) (f : Update) :
    (slot a q n f).length=15*(n+6) := by
  simp only [slot,body,finish,List.length_append,size,length,trainLength,cost,
    (by decide : ∀b,(lead b).length=4),(by decide : ∀b,(settle b).length=5),show exit.length=10 by rfl]
  omega

def pair (y : Row) (k : Nat) (a b : Bool) :=
  Tern.lamp y (5*k+2)=a ∧ Tern.lamp y (5*k+4)=b

variable {x : Row} {ys : List Nat} {u : Data} {f : Update} {a : Bool}
    {q : Nat → Query} {j n : Nat}

theorem one (h : Held x (codes (send (q j))++ys) 20 (word (stage u))) :
    Held (stepBy x 5) ys 20 (word (stage u)) ∧ pair (film x) 0 false (test u (q j)) := by
  obtain ⟨b,c⟩ := execute h (sendOK (q j) u)
  rw [sendLength] at b c
  refine ⟨b,?_⟩
  have d := (c 2 (by decide)).2 rfl
  have e := (c 4 (by decide)).2 rfl
  cases z : test u (q j) <;> rw [z] at d e <;> exact ⟨d,e⟩

theorem through (h : Held x (codes (train q j n)++ys) 20 (word (stage u))) :
    Held (stepBy x (5*n)) ys 20 (word (stage u)) ∧
    ∀k,k<n → pair (film x) k false (test u (q (j+k))) := by
  induction n generalizing j x with
  | zero => rw [Nat.mul_zero,stepBy_zero]; exact ⟨h,fun k l => by omega⟩
  | succ n ih =>
    rw [train,append,List.append_assoc] at h
    obtain ⟨b,c⟩ := one (q:=q) (j:=j) h
    obtain ⟨d,e⟩ := ih b
    rw [show 5*(n+1)=5+5*n by omega,stepBy_add]
    refine ⟨d,?_⟩
    intro k l
    cases k with
    | zero => exact c
    | succ k =>
      have v := e k (by omega)
      rw [place,pair,← atLamp,← atLamp,← compose,← compose,
        show 5+(5*k+2)=5*(k+1)+2 by omega,show 5+(5*k+4)=5*(k+1)+4 by omega,
        show j+1+k=j+(k+1) by omega] at v
      rw [pair,← atLamp,← atLamp]
      exact v

theorem ending (h : Held x (codes (finish f)++ys) 20 (word (stage u))) :
    Held (stepBy x 20) ys 20 (entry (f u)) ∧ ∀k,k<4 → pair (film x) k false false := by
  have z := periodicCheck (periodicCheck (lookup f u))
  have v : verify 0 (entryState (f u)) 0 (finish f) (stage u)=true := concat (exitOK u) z
  obtain ⟨b,c⟩ := execute h v
  have l : (finish f).length=20 := by rw [finish,List.length_append,cost]; rfl
  rw [l,(packet _).1] at b
  rw [l] at c
  refine ⟨b,?_⟩
  intro k r
  exact ⟨(c _ (by omega)).2 (by simp [watched]),(c _ (by omega)).2 (by simp [watched])⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Selector
