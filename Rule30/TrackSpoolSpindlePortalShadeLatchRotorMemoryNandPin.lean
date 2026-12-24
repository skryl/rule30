import Rule30.TrackSpoolSpindlePortalShadeLatchRotorMemoryNand

/-!
A single live ray expands to the phase and its complementary
marker. The positive product is visible in the set marker, then
three zero rays leave NAND as a single ray ready for reuse.
The second operand is one cell at the 81-tick cut.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 13000
set_option maxHeartbeats 26000000

namespace Shade.Latch.Rotor.Memory.Nand
open Five.Break (Gate)

def dual (a : Bool) : Mark := if a then 0 else 2

def widen (a : Bool) : Gate :=
  ⟨a.toNat,1,147,0x1ffd98af18ba7295311f7a1c106c264984c5e,35,raw (phase a) (dual a),
    digits "021221020212210202122102021221020212210202122102021210002020002212120222121212120"⟩

def narrow (b : Bool) : Gate :=
  ⟨raw 1 (mark b),35,3,0,1,(!b).toNat,digits "2102210222121221210"⟩

theorem checkWide (a : Bool) : (widen a).Valid := by
  unfold Five.Break.Gate.Valid
  decide +revert +kernel

theorem checkNarrow (b : Bool) : (narrow b).Valid := by
  unfold Five.Break.Gate.Valid
  decide +revert +kernel

def expand := (widen false).load
def emit := (narrow false).load
def slot (c : Bool) (s : Tape) := expand (write c (emit s))

variable {x s : Tape} {n : Nat} {a b c : Bool}

theorem arrive (l : 2≤n) (d : drop x (n+1)=expand s) :
    drop (steps x 81) (n+113)=frame (phase (x n)) (dual (x n)) s := by
  have w : Window x n 1 (x n).toNat.testBit := by
    intro i hi
    rw [show i=0 by omega,Nat.add_zero]
    cases x n <;> rfl
  obtain ⟨h,u⟩ := Five.Break.Gate.run (s:=s) (checkWide (x n)) l w d
  exact combine h u

theorem send (l : 2≤n) (d : drop x n=frame 1 (mark b) (emit s)) :
    steps x 19 (n+37)=(!b) ∧ drop (steps x 19) (n+38)=s := by
  obtain ⟨h,w⟩ := Stage.unpack d
  obtain ⟨p,u⟩ := Five.Break.Gate.run (s:=s) (checkNarrow b) l h w
  have e := p 0 (by change 0<1; decide)
  change steps x 19 (n+37+0)=(!b).toNat.testBit 0 at e
  exact ⟨e.trans (by cases b <;> rfl),u⟩

theorem pin (d : drop x n=frame (phase a) (dual a) (write c s)) :
    x (n+10)=a ∧ x (n+12)=(!a) ∧ x (n+38)=c := by
  obtain ⟨p,q⟩ := pair d
  refine ⟨p,q.trans (by cases a <;> rfl),?_⟩
  change drop x n 38=_
  rw [d]
  cases c <;> rfl

theorem product (d : drop x n=frame 1 (mark b) s) :
    x (n+7)=b ∧ x (n+10)=true ∧ x (n+12)=true := by
  have p := (Stage.unpack d).1
  exact ⟨(p 7 (by decide)).trans (by cases b <;> rfl),
    (p 10 (by decide)).trans (by cases b <;> rfl),
    (p 12 (by decide)).trans (by cases b <;> rfl)⟩

theorem checkpoint (l : 2≤n) (d : drop x (n+1)=slot c s) :
    drop (steps x 161) (n+249)=frame 1 (mark (x n && c)) (emit s) := by
  rw [show 161=81+80 by rfl,steps_add,show n+249=n+113+136 by rfl]
  exact record (by omega) (arrive l d)

theorem pulseAt (l : 2≤n) (d : drop x (n+1)=slot c s) :
    steps x 180 (n+286)=(!(x n && c)) ∧ drop (steps x 180) (n+286+1)=s := by
  rw [show 180=161+19 by rfl,steps_add,show n+286=n+249+37 by rfl]
  exact send (by omega) (checkpoint l d)

/-- The alternate row is a diagnostic. Ordinary execution already
supplies the pin read in `pin`. -/
theorem change (d : drop x n=frame (phase a) (dual a) (write c s)) (v : Bool) :
    drop (replace x (n+38) v) n=frame (phase a) (dual a) (write v s) := by
  funext i
  rw [drop,replace]
  by_cases h : i=38
  · subst i
    rw [if_pos rfl]
    cases v <;> rfl
  rw [if_neg (by omega)]
  have e := congrFun d i
  rw [drop] at e
  rw [e,frame,frame,Rec.concat,Rec.concat]
  split
  · rfl
  change (write c s) (i-35)=(write v s) (i-35)
  rw [write,write,Five.Break.Gate.load,Five.Break.Gate.load,Rec.concat,Rec.concat]
  change (if i-35<136 then (writeGate c false 0).word.testBit (i-35)
    else Repeat.unscan stock s (i-35-136))=
    (if i-35<136 then (writeGate v false 0).word.testBit (i-35)
    else Repeat.unscan stock s (i-35-136))
  split
  · have u : ∀(p q : Bool) (j : Fin 136),j.val≠3 →
        (writeGate p false 0).word.testBit j.val=(writeGate q false 0).word.testBit j.val := by
      decide +kernel
    exact u c v ⟨i-35,by assumption⟩ (by simp;omega)
  rfl

theorem diagnostic (l : 2≤n) (d : drop x (n+1)=slot c s) (v : Bool) :
    let y := replace (steps x 81) (n+151) v
    steps y 99 (n+286)=(!(x n && v)) ∧ drop (steps y 99) (n+286+1)=s := by
  have h := change (a:=x n) (c:=c) (s:=emit s) (arrive l d) v
  rw [show n+113+38=n+151 by rfl] at h
  dsimp only
  rw [show 99=80+19 by rfl,steps_add,show n+286=n+113+136+37 by rfl]
  exact send (by omega) (record (by omega) h)

theorem stream (k : Nat) : fillTrace (train (digits "02122102") [] k) Odd.wall=Odd.wall := by
  have p : fillTrace (digits "02122102") Odd.wall=Odd.wall := by
    change fill cold (fill hot (fill warm (fill hot (fill hot (fill warm
      (fill cold (fill hot (Odd.ring 14))))))))=_
    rw [Odd.propagate 14 1 hot (by decide),Odd.propagate 1 7 cold (by decide),
      Odd.propagate 7 8 warm (by decide),Odd.propagate 8 11 hot (by decide),
      Odd.propagate 11 4 hot (by decide),Odd.propagate 4 13 warm (by decide),
      Odd.propagate 13 2 hot (by decide),Odd.propagate 2 14 cold (by decide)]
    rfl
  induction k with
  | zero => rfl
  | succ k ih => rw [train,fill_append,ih,p]

theorem holding (c : Bool) : write c Odd.wall=Rec.concat (patch c).testBit 16 Odd.wall := by
  have h := Repeat.unpacked stock Odd.wall
  rw [show fillTrace stock Odd.wall=Odd.wall from stream 10] at h
  change Rec.concat (writeGate c false 0).word.testBit 136 (Repeat.unscan stock Odd.wall)=_
  rw [h]
  funext i
  rw [Rec.concat]
  split
  · have e : ∀(p : Bool) (j : Fin 136), (writeGate p false 0).word.testBit j.val=
        Rec.concat (patch p).testBit 16 Odd.wall j.val := by decide +kernel
    exact e c ⟨i,by assumption⟩
  rw [Rec.concat,if_neg (by omega),Odd.wall,Odd.ring,Odd.ring,
    show (i-136)%4=(i-16)%4 by omega]

theorem retained {m : Mark} (l : 2≤n)
    (d : drop x n=frame (phase a) m (Rec.concat (patch c).testBit 16 Odd.wall)) (k : Nat) :
    drop (steps x (80+16*k)) (n+136+24*k)=frame 1 (mark (a && c)) Odd.wall := by
  rw [←holding] at d
  have h := endless (by omega) (record l d) (4*k)
  rw [lap,←steps_add,←Nat.mul_assoc,←Nat.mul_assoc] at h
  exact h

end Shade.Latch.Rotor.Memory.Nand
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
