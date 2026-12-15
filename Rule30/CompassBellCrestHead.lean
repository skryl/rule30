import Rule30.CompassBellCrestCode

/-!
A single physical site at the old Bell pilot still supplies the head.
The marked singleton is the one launch whose age is the first pulse
at its own rear digit. Input storage, arithmetic decoding and the new
clock are on one orbit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open Port (master)
open Port.Signal (size grow steps nextWord)

open Port (reads tag observed_bound length_bound now now_value screenAt)
open Port.Signal (Data)

def tape (n : Nat) : Word :=
  if h : n=0 then []
  else decide ((n+1)%26=13 ∨ (n+1)%26=9)::tape (n/64)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

variable (B : Nat) (p : Target) (j : Nat) (b : Bool) (w : Word)

theorem recover : tape (body p j w)=w := by
  induction w generalizing j with
  | nil => rw [body,tape,dif_pos (by decide)]
  | cons a u ih =>
    have v := charge p j a u.head?
    dsimp only at v
    have q : body p j (a::u)/64=body p (j+1) u := by rw [body];omega
    rw [tape,dif_neg (by rw [body];omega),hue,q,ih,List.head?_cons]
    cases armed p j <;> cases a <;> rfl

theorem active :
    Port.Signal.address (unit (B+j)*(body p j w+1))=B+j := by
  have g := Nat.mul_pos (Bell.positive (B+j)) (Nat.succ_pos (body p j w))
  have v := odd_digit p j w
  have e : unit (B+j)*(body p j w+1)-1+1=
      2^(6*(B+j))*(2*(body p j w/2)+1) := by
    rw [Nat.sub_add_cancel g,unit]
    congr 1
    omega
  rw [Port.Signal.address,←(Turn.address e).1]
  omega

private theorem check (o a b : Bool) :
    (Packet.evolve HeadPilot.word ((96+32*(sign o*label a (some b)))%26)).testBit 11=b := by
  decide +revert +kernel

theorem head (d : Word) :
    frame (master d) (date B p j (b::w)) 11=b := by
  rw [screenAt d _ _ (by decide),Bridge.upper _ _ (by decide),
    show (11:Int)=↑(11:Nat) from rfl,HeadPilot.upper _ 11 (by decide)]
  have a : unit (B+j)*(body p j (b::w)+1)%13=
      sign (odd (B+j))*label (armed p j) (some b)%13 := by
    rw [Nat.mul_mod,alternates,Nat.mul_mod (sign (odd (B+j))) (label _ _),
      ←List.head?_cons,←hue,Nat.mod_mod_of_dvd _ (by decide : 13∣26),
      show sign (odd (B+j))%13=sign (odd (B+j)) by cases odd (B+j) <;> rfl]
  have e : (96+date B p j (b::w))%26=
      (96+32*(sign (odd (B+j))*label (armed p j) (some b)))%26 := by
    rw [date,size,Nat.mul_assoc]
    omega
  rw [e,check]

def readout (M : Nat) (x : Row) : Data :=
  let r := Port.query M x
  let s := now (tag r.1 r.2) x ((M/832).log2+1)/32
  let a := Port.Signal.address s
  ⟨r.1,r.2,a-B,tape (s/unit a-1)⟩

def row (u : Word) := frame (master (tag p u)) (date B p j w)

theorem decoded (u : Word) {M : Nat} (h : Span.covers (row B p j w u) M) :
    readout B M (row B p j w u)=⟨p,u,j,w⟩ := by
  have l := observed_bound (tag p u) (t:=date B p j w) h
  have r := length_bound (tag p u)
  have k : M/832<2^((M/832).log2+1) := Nat.lt_log2_self
  rw [row,readout,reads p u _ (by omega)]
  dsimp only
  rw [now_value,Nat.mod_eq_of_lt (by omega),date,size,Nat.mul_assoc,
    Nat.mul_div_cancel_left _ (by decide),active]
  rw [Nat.mul_div_cancel_left _ (Bell.positive _),Nat.add_sub_cancel,recover,
    Nat.add_sub_cancel_left]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
