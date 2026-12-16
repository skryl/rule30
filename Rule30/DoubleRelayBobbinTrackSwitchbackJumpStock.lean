import Rule30.DoubleRelayBobbinTrackSwitchbackJump
import Rule30.HiddenTileBirchTail

/-! Effective truth-table synthesis and a common western supply.
Op n+1 is physically consumed on either path, including a bypass. -/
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

def pack (a b c d : Bool) : Nibble := ⟨a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat, by
  cases a <;> cases b <;> cases c <;> cases d <;> decide⟩
def compile (g : Bool → Bool → Bool) :=
  pack (g false false) (g true false) (g false true) (g true true)

theorem correct (g : Bool → Bool → Bool) (b v : Bool) : eval (compile g) b v=g b v := by
  have e : ∀a b c d,eval (pack a b c d) false false=a ∧
    eval (pack a b c d) true false=b ∧ eval (pack a b c d) false true=c ∧
    eval (pack a b c d) true true=d := by decide +kernel
  have s := e (g false false) (g true false) (g false true) (g true true)
  cases b <;> cases v
  · exact s.1
  · exact s.2.2.1
  · exact s.2.1
  exact s.2.2.2

def layers (w : Program) (i : Nat) : Nat → Row
  | 0 => fun _=>false
  | n+1 => slot (w i) (layers w (i+1) n)
termination_by n => n

def wire (w : Program) (i : Nat) : Row := fun j =>
  if j<0 then layers w i ((-j).toNat/45870+1) j else false

theorem stable (w : Program) (i n m : Nat) (j : Int) (l : j<0)
    (e : -j≤45870*↑n) (f : -j≤45870*↑m) :
    layers w i n j=layers w i m j := by
  induction n generalizing i m j with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [layers,layers]
      apply same _ l
      intro r p z
      exact ih _ _ _ z (by omega) (by omega)

theorem installed (w : Program) (i : Nat) :
    LeftEq (wire w i) (slot (w i) (wire w (i+1))) := by
  intro j l
  rw [wire,if_pos l,layers]
  apply same _ l
  intro r p z
  rw [wire,if_pos z]
  exact stable _ _ _ _ _ z (by omega) (by omega)


def Loops (w : Program) (j k : Nat) := 0<k ∧ ∀n,j≤n → w (n+k)=w n

def StateOK (i : Nibble) := i=4 ∨ i=5 ∨ i=6
def Placed (w : Program) (j : Nat) (x : Row) (i : Nibble) :=
  Ready x (wire w j) i

variable {w : Program} {j k : Nat}

theorem repeating (h : Loops w j k) :
    wire w (j+k)=wire w j := by
  have a (m n : Nat) (l : j≤n) : layers w (n+k) m=layers w n m := by
    induction m generalizing n with
    | zero => simp [layers]
    | succ m ih =>
      rw [layers,layers,h.2 n l,Nat.add_right_comm n k,ih (n+1) (by omega)]
  funext s
  rw [wire,wire,a _ _ (Nat.le_refl j)]

theorem issued (a : Placed w j x i) : Ready x (slot (w j) (wire w (j+1))) i :=
  ⟨a.base.trans (installed w j),a.word⟩

theorem jump (a : Placed w j x 4) :
    Placed w (j+1) (run x 45870) 6 ∧ Clip x 45870 (·=15679) :=
  bypass (issued a)

theorem ask (a : Placed w j x (late b)) :
    Placed w (j+1) (run x 45870) (destination (eval (w j) b (sample x b))) ∧
      Clip x 45870 (fun t=>b=false ∧ t=2109) :=
  active (issued a)

theorem cycle (a : Placed w j x i) (h : StateOK i) :
    ∃r,StateOK r ∧ Placed w (j+1) (run x 45870) r := by
  have q (b : Bool) (e : i=late b) :
      ∃r,StateOK r ∧ Placed w (j+1) (run x 45870) r := by
    rw [e] at a
    have s := (ask a).1
    exact ⟨_,by cases eval (w j) b (sample x b) <;> unfold StateOK <;> decide,s⟩
  rcases h with rfl|rfl|rfl
  · exact ⟨_,Or.inr (Or.inr rfl),(jump a).1⟩
  · exact q false rfl
  exact q true rfl

theorem cycles (a : Placed w j x i) (h : StateOK i) (n : Nat) :
    ∃r,StateOK r ∧ Placed w (j+n) (run x (45870*n)) r := by
  induction n with
  | zero => exact ⟨i,h,a⟩
  | succ n ih =>
    obtain ⟨r,p,q⟩ := ih
    rw [Nat.mul_succ,run_add]
    exact cycle q p

end Rule30.TrackChime.Switchback.Fork.Jump
