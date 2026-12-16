import Rule30.DoubleRelayBobbinTrackSwitchbackForkEdit

/-! A single fixed-duration slot implements any Boolean function of the
active pin and the cell it reads. A one branches over the next opcode,
keeping a pending visit in a third label. -/
namespace Rule30.TrackChime.Switchback.Fork.Jump
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}

abbrev Program := Nat → Nibble

def eval (f : Nibble) (b v : Bool) := f.val.testBit (b.toNat+2*v.toNat)
def destination (r : Bool) : Nibble := if r then 4 else 5
def instruction (f : Nibble) : TagRelay.Sixteen.Switch.Program :=
  match f.val with
  | 0 => [.spin 1,.key true,.spin 5,.key true,.spin 4,.key true,.spin 4,.key true,.spin 10,.key false,.key true]
  | 1 => [.spin 5,.key true,.key true,.spin 6,.key true,.spin 1,.key true,.key true,.spin 2,.key false,.spin 10]
  | 2 => [.spin 1,.key true,.spin 6,.key true,.spin 3,.key true,.key true,.key false,.spin 5,.key false,.spin 9]
  | 3 => [.spin 2,.key false,.spin 3,.key false,.spin 12,.key true,.spin 5,.key true,.spin 1,.key false,.spin 1,.key true]
  | 4 => [.spin 1,.key false,.spin 4,.key true,.spin 4,.key false,.key true,.spin 4,.key true,.spin 5,.key false,.spin 6]
  | 5 => [.spin 1,.key false,.spin 4,.key true,.spin 4,.key false,.key false,.spin 1,.key true,.spin 6,.key true,.spin 8]
  | 6 => [.spin 2,.key true,.key false,.spin 2,.key true,.spin 3,.key true,.spin 3,.key true,.spin 6,.key true,.spin 8]
  | 7 => [.spin 1,.key false,.spin 1,.key true,.spin 2,.key true,.key true,.spin 2,.key true,.spin 4,.key true,.spin 14]
  | 8 => [.spin 6,.key false,.key false,.key true,.spin 3,.key true,.spin 5,.key false,.key false,.spin 10]
  | 9 => [.spin 6,.key true,.spin 9,.key false,.key true,.spin 5,.key true,.key true,.spin 2,.key true,.spin 2]
  | 10 => [.key false,.spin 1,.key false,.spin 6,.key true,.spin 2,.key false,.spin 1,.key true,.spin 6,.key true,.spin 8]
  | 11 => [.spin 3,.key true,.key false,.spin 8,.key true,.spin 5,.key true,.spin 4,.key true,.spin 1,.key false,.spin 3]
  | 12 => [.spin 10,.key false,.spin 3,.key true,.spin 4,.key true,.spin 1,.key false,.spin 2,.key true,.key false,.spin 4]
  | 13 => [.spin 1,.key true,.spin 6,.key true,.spin 3,.key true,.spin 1,.key true,.spin 1,.key false,.spin 1,.key false,.spin 11]
  | 14 => [.key true,.spin 9,.key true,.spin 3,.key true,.spin 4,.key true,.spin 2,.key false,.spin 3,.key false,.spin 3]
  | 15 => [.spin 6,.key false,.key false,.key true,.spin 4,.key true,.spin 3,.key true,.spin 10,.key true,.spin 1]
  | _ => []

def tape (f : Nibble) (y : Row) := Bridge.drive (instruction f) y
def slot (f : Nibble) (y : Row) := ForwardLoom.B75.Diagonal.issue (tape f y)

theorem geometry (f : Nibble) :
    Bridge.gap (instruction f)=2551 ∧ Bridge.date (instruction f)=32300 := by
  decide +revert +kernel

theorem logic (f : Nibble) :
    (∀b v,Bridge.station (instruction f) (branch b v)=destination (eval f b v)) ∧
      Bridge.station (instruction f) 5=6 := by
  decide +revert +kernel

theorem same (f : Nibble) {j : Int} (l : j<0)
    (q : ∀k : Int,j+45870≤k → k<0 → x k=y k) : slot f x j=slot f y j := by
  apply ForwardLoom.B75.Diagonal.same l
  intro r p z
  apply Bridge.same _ z
  intro k a e
  rw [(geometry _).2] at a
  exact q _ (by omega) e

def mark := test 19

def Clip (x : Row) (n : Nat) (p : Nat → Prop) :=
  Blank x ∧ (Blank (run x n) → ∀d t,t<n → (mark d x t ↔ p t))

variable {p q r : Nat → Prop}

theorem Clip.append (a : Clip x n p) (b : Clip (run x n) m q) :
    Clip x (n+m) (glue n p q) := by
  refine ⟨a.1,?_⟩
  intro g d t u
  rw [run_add] at g
  by_cases e : t<n
  · rw [glue,if_pos e]
    exact a.2 b.1 d t e
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  rw [mark,Beacon.Long.shift,glue,if_neg e,Nat.add_sub_cancel_left]
  exact b.2 g d v (by omega)

theorem Clip.rename (a : Clip x n p) (g : ∀t,t<n → (p t ↔ r t)) : Clip x n r :=
  ⟨a.1,fun z d t u=>(a.2 z d t u).trans (g t u)⟩

theorem single (a : Frame 19 x n i) : Clip x n (fun t=>i=5 ∧ t=2109) :=
  ⟨a.blank,fun g d _=>a.exact g d⟩

theorem gateFrame (a : Ready x (ForwardLoom.B75.Diagonal.issue y) i) : Frame 19 x 13570 i := by
  rw [ForwardLoom.B75.Diagonal.issue] at a
  exact Beacon.Long.standard a (by decide) (by decide) (by decide) (by decide)

theorem frame {f : Nibble} (a : Ready x (tape f y) i) : Frame 19 x 32300 i := by
  rw [tape,Bridge.drive,Cross.issue,(geometry f).1] at a
  exact Beacon.Long.standard a (by decide) (by decide) (by decide) (by decide)

theorem send {f : Nibble} (a : Ready x (tape f y) i) :
    Ready (run x 32300) y (Bridge.station (instruction f) i) := by
  have p := Bridge.send (instruction f) a
  rw [(geometry f).2] at p
  exact p

theorem bypass {f : Nibble} (a : Ready x (slot f y) 4) :
    Ready (run x 45870) y 6 ∧ Clip x 45870 (·=15679) := by
  have u := ForwardLoom.B75.Diagonal.quiet (j:=5) a ForwardLoom.B75.Diagonal.bypass4
  have q := send u
  rw [←run_add,(logic _).2] at q
  refine ⟨q,?_⟩
  apply ((single (gateFrame a)).append (single (frame u))).rename
  intro t _
  simp [glue]
  omega

theorem active {f : Nibble} (a : Ready x (slot f y) (late b)) :
    Ready (run x 45870) y (destination (eval f b (sample x b))) ∧
    Clip x 45870 (fun t=>b=false ∧ t=2109) := by
  have u := gate a
  have q := send u
  rw [←run_add,(logic _).1] at q
  refine ⟨q,?_⟩
  apply ((single (gateFrame a)).append (single (frame u))).rename
  intro t _
  have z := (by decide : ∀b v,branch b v≠5) b (sample x b)
  cases b <;> simp [glue,late,z] <;> (repeat split) <;> omega

end Rule30.TrackChime.Switchback.Fork.Jump
