import Rule30.BobbinRelayRailCountCompare

/-!
Two exact ways to align a comparison at a common output. Three
unused rays preserve either selected label with no extra scans.
Twenty-four ordinary P instructions preserve all five labels at a
cost of seventy-two scans and 864 rays.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Fixed
open RingScan Carry Shadow.Control
set_option Elab.async false

def pad (a : Nat) (s : Tape) := Rec.concat dark (3*a) s
def keep : Program := fun _ => false
def base := Rail.stock keep 0

variable {x s : Tape} {n a : Nat} {v : Bool} {q : State}

theorem idles (v : Bool) (a : Nat) : sweep (key (label v)) dark (3*a)=key (label v) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show 3*(a+1)=3*a+1+1+1 by omega,sweep,sweep,sweep,ih]
    cases v <;> rfl

theorem straighten (h : Contact.Ready x n (label v) (pad a s)) :
    Contact.Ready x (n+3*a) (label v) s := by
  have e (i : Nat) (l : i<3*a) : drop x n i=dark i :=
    (congrFun h.tail i).trans (if_pos l)
  constructor
  · rw [stream,Rail.agree e,h.active,idles]
  rw [Rec.split,h.tail,pad,Rec.tail]

theorem period (q : State) : Rail.value q keep 24=q := by decide +revert +kernel

theorem delay (h : Contact.Ready x n q base) (a : Nat) :
    Contact.Ready (passes x (72*a)) (n+864*a) q base := by
  induction a generalizing x n with
  | zero => exact h
  | succ a ih =>
    have t := reaches (f:=keep) h 24
    have e : Rail.stock keep 24=base := Rail.equal (f:=keep) (g:=keep) (fun _ => rfl)
    rw [e,period] at t
    rw [show 72*(a+1)=72+72*a by omega,passes_add,show n+864*(a+1)=n+864+864*a by omega]
    exact ih t

theorem read (h : Contact.Ready x n (label v) base) :
    passes x 3 (n+9)=(!v) :=
  ((advance (f:=keep) (j:=0) h).1 9 (by decide)).trans (gates keep v).2.2.2.1

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Fixed
