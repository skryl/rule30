import Rule30.TagRelayApexPinRetry
import Rule30.TagRelayApexBeaconLongTable

/-! Recoding the retry controller for an unclocked stationary detector.
At an acknowledgment the next step only needs the retained sender bit.
A second representative for mark 3 exposes phase 5 and lands in the
same reset class as mark 2, for either value of the writable sample. -/
namespace Rule30.TagRelay.Apex.Pin.Lamp
open HiddenTile.Holly.Home.Sixteen (Nibble Ready placed)
open Serial (Edits)
open Retry (relay source sent delivered fired block flag carrier)
set_option Elab.async false

def label (m : Mark) : Nibble := if m=3 then 5 else encode m
def table (n : Nat) : Table := fun m u => label (relay n m u)
def program : Stream.Program := fun n => Pin.command (table n)
def tape := Stream.tape program
def state (b : Bool) (e : Edits) (n : Nat) := Serial.state relay (source b) e n
def Prepared (x : Row) (b : Bool) := Ready x (tape 0) (label (source b))
def input (b : Bool) := Stream.input program (label (source b))

theorem signal (m : Mark) : sense (label m)=head m := by decide +revert +kernel

theorem unique (m : Mark) : label m=5 ↔ m=3 := by decide +revert +kernel

theorem merge (m : Mark) (u : Bool) :
    decode (arrive (label m) u)=(if m=3 then 2 else m,u) := by decide +revert +kernel

theorem valid (b : Bool) (e : Edits) (n : Nat) : state b e n=3 → n%5=4 := by
  cases n with
  | zero =>
    change source b=3 → _
    cases b <;> decide
  | succ n =>
    have p : ∀j : Fin 5,∀m : Mark,∀u : Bool,relay j.val m u=3 → j.val=3 := by decide +kernel
    have f : relay n=relay (n%5) := by unfold relay;rw [Nat.mod_mod]
    rw [state,Serial.state,f]
    intro h
    have q : n%5=3 := p ⟨n%5,by omega⟩ _ _ h
    omega

theorem step (b : Bool) (e : Edits) (n : Nat) (u : Bool) :
    choose (table n) (arrive (label (state b e n)) u)=label (relay n (state b e n) u) := by
  rw [choose,merge,table]
  by_cases h : state b e n=3
  · rw [if_pos h,h,Retry.relay,valid b e n h]
    exact (by decide +kernel : ∀v : Bool,label (Retry.reset 2 v)=label (Retry.reset 3 v)) u
  rw [if_neg h]

variable {x : Row} {b : Bool} {e : Edits}

theorem prepared (b : Bool) : Prepared (input b) b := placed _ _

theorem resume (g : Prepared x b) (e : Edits) (n : Nat) :
    Ready (Serial.frame x e n) (tape n) (label (state b e n)) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    have a : Ready (Serial.frame x e n) (drive (table n) (tape (n+1)))
        (label (state b e n)) :=
      ⟨ih.base.trans (Stream.installed program n),ih.word⟩
    have u : Serial.read (Serial.frame x e n)=head (state b e n) :=
      (Pin.generated a).trans (signal _)
    rw [Serial.frame,Serial.applyAt,u]
    have q := selected a ((e n).getD (head (state b e n)))
    rw [step] at q
    exact q

theorem powered (g : Prepared x b) (e : Edits) (n : Nat) :
    Ready (Serial.frame x e n) (drive (table n) (tape (n+1))) (label (state b e n)) :=
  let h := resume g e n
  ⟨h.base.trans (Stream.installed program n),h.word⟩

theorem emit (g : Prepared x b) (e : Edits) :
    sent x e=Retry.generated (source b) e :=
  funext fun n => (Pin.generated (powered g e n)).trans (signal _)

theorem get (g : Prepared x b) (e : Edits) :
    delivered x e=Retry.received (source b) e := by
  funext n
  have a : Serial.read (Serial.frame x e n)=Retry.generated (source b) e n :=
    congrFun (emit g e) n
  rw [Retry.delivered,Serial.applyAt,write,replace,if_pos rfl,a]
  rfl

theorem train (g : Prepared x b) (e : Edits) (n : Nat) :
    block (sent x e) (n+1)=if fired b e then flag else Retry.data false := by
  rw [emit g,Retry.retry]

theorem opening (b : Bool) (e : Edits) (n : Nat) :
    Retry.latch (Retry.current (source b) e n) (Retry.received (source b) e (5*n))=fired b e := by
  have h := (Retry.frame (source b) e n).2.2.2
  rw [Retry.armed] at h
  exact (by decide +kernel : ∀u v : Bool,carrier v=carrier u → u=v) _ _ h

/-- Authentication holds even for unrestricted replacements, including
forged high bits. A marked opening and an actual received word are both
necessary. The opening itself cannot already be such a word. -/
theorem authenticate (g : Prepared x b) (e : Edits) (n : Nat) :
    label (state b e (5*n+4))=5 ↔
      0<n ∧ fired b e=true ∧ block (delivered x e) n=flag := by
  have a : ∀u v : Bool,Retry.ack u v=3 ↔ u=true ∧ v=true := by decide +kernel
  rw [unique,state,(Retry.frame _ _ _).2.1,opening,a,Retry.hit,decide_eq_true_eq,get g]
  refine ⟨fun p => ⟨?_,p⟩,fun p => p.2⟩
  cases n with
  | succ => omega
  | zero =>
    have v : Retry.received (source b) e 0=false := congrArg Prod.fst p.2
    have w : fired b e=true := p.1
    change (e 0).getD (head (source b))=false at v
    cases b <;> simp [Retry.fired,head,Retry.source] at v w
    exact False.elim (Bool.noConfusion (v.symm.trans w))

end Rule30.TagRelay.Apex.Pin.Lamp
