import Rule30.CompassBellPortInstall

/-!
A launch reader. The program and original tape come from the
permanent positions. The current tape comes from the carries.
One literal upper cell independently chooses the appendant.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
open Pulse (Word)
open Plan (Target)
open Ruler (frame)

def tape (n : Nat) : Word :=
  if h : n≤1 then []
  else decide ((n+1)%26=13 ∨ (n+1)%26=17)::tape (n/64)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def address (s : Nat) := Gray.index (s-1)/6

variable (p : Target) (j : Nat) (w : Word)

theorem recover : tape (body p j w)=w := by
  induction w generalizing j with
  | nil => rw [body,tape,dif_pos (by decide)]
  | cons b w ih =>
    have v := charge p j b w.head?
    dsimp only at v
    have q : body p j (b::w)/64=body p (j+1) w := by rw [body];omega
    rw [tape,dif_neg (by rw [body];omega),hue,q,ih,List.head?_cons]
    cases armed p j <;> cases b <;> rfl

theorem active : address (index p j w)=j := by
  have g := Nat.mul_pos (Bell.positive j) (Nat.succ_pos (body p j w))
  rw [address,index]
  cases w with
  | nil =>
    have c : unit j*(body p j []+1)-1+1=2^(6*j+1)*(2*0+1) := by
      rw [Nat.sub_add_cancel g,body,unit,Nat.pow_succ,Nat.mul_one]
    rw [←(Turn.address c).1]
    omega
  | cons b w =>
    have a := odd_digit p j b w
    have c : unit j*(body p j (b::w)+1)-1+1=
        2^(6*j)*(2*(body p j (b::w)/2)+1) := by
      rw [Nat.sub_add_cancel g,unit]
      congr 1
      omega
    rw [←(Turn.address c).1]
    omega

private theorem check (o a : Bool) (h : Option Bool) :
    (Packet.evolve HeadPilot.word ((96+32*(sign o*code a h))%26)).testBit 11=
      decide (h=some true) := by
  cases h with
  | none => decide +revert +kernel
  | some b => decide +revert +kernel

theorem head (d : Word) :
    frame (master d) (date p j w) 11=decide (w.head?=some true) := by
  rw [screenAt d _ _ (by decide),Bridge.upper _ _ (by decide),
    show (11:Int)=↑(11:Nat) from rfl,HeadPilot.upper _ 11 (by decide)]
  have e : (96+date p j w)%26=(96+32*(sign (odd j)*code (armed p j) w.head?))%26 := by
    have a : index p j w%13=sign (odd j)*code (armed p j) w.head?%13 := by
      rw [index,Nat.mul_mod,alternates,Nat.mul_mod (sign (odd j)) (code _ _),
        ←hue,Nat.mod_mod_of_dvd _ (by decide : 13∣26),show sign (odd j)%13=sign (odd j) by
          cases odd j <;> rfl]
    rw [date]
    omega
  rw [e,check]

structure Data where
  source : Target
  fixed : Word
  slot : Nat
  current : Word

def readout (B : Nat) (x : Row) : Data :=
  let r := query B x
  let s := now (tag r.1 r.2) x ((B/832).log2+1)/32
  let a := address s
  ⟨r.1,r.2,a,tape (s/unit a-1)⟩

def row (u : Word) := frame (master (tag p u)) (date p j w)

theorem decoded (u : Word) {B : Nat} (h : Span.covers (row p j w u) B) :
    readout B (row p j w u)=⟨p,u,j,w⟩ := by
  have l := observed_bound (tag p u) (t:=date p j w) h
  have r := length_bound (tag p u)
  have k : B/832<2^((B/832).log2+1) := Nat.lt_log2_self
  rw [row,readout,reads p u _ (by omega)]
  dsimp only
  rw [now_value,Nat.mod_eq_of_lt (by omega),date,Nat.mul_div_cancel_left _ (by decide),active]
  rw [index,Nat.mul_div_cancel_left _ (Bell.positive _),Nat.add_sub_cancel,recover]

end Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
