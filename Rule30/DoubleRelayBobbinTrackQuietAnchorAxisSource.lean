import Rule30.DoubleRelayBobbinTrackQuietAnchorAxisChoose

/-! A neutral seven-bit block transmits its label silently.
Two fixed guard changes turn that same block into a reader
that appends either nothing or two copies of 101. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Axis
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Four (relay source table)
set_option Elab.async false


def block (hot x : Bool) : Word := [false,!x,hot,x,false,hot,false]
def cold (w : Word) := w.flatMap (block false)
def data (b : Bool) : Nat → Word → Word
  | 0,w => block true b ++ cold w
  | _+1,[] => block true b
  | j+1,x::w => block false x ++ data b j w

def packet (b : Bool) (j : Nat) (w : Word) := Weave.input (data b j w)
def value (b : Bool) : Word := if b then [true,false,true,true,false,true] else []

theorem coldSize (w : Word) : (cold w).length=7*w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [cold,List.flatMap_cons,←cold,List.length_append,List.length_cons,ih]
    change 7+_=_
    omega

theorem size (b : Bool) (j : Nat) (w : Word) : (data b j w).length=7*(w.length+1) := by
  induction j generalizing w with
  | zero =>
    rw [data,List.length_append,coldSize]
    change 7+_=_
    omega
  | succ j ih =>
    cases w with
    | nil => rfl
    | cons x w =>
      rw [data,List.length_append,List.length_cons,ih]
      change 7+_=_
      omega

theorem zero (x : Bool) : relay.walk false false (block false x)=(false,[]) := by
  cases x <;> rfl

theorem silent (w : Word) : relay.walk false false (cold w)=(false,[]) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [cold,List.flatMap_cons,←cold,Weave.Machine.append,zero]
    dsimp only
    rw [ih]
    rfl

theorem hot (x : Bool) : relay.walk false false (block true x)=(false,value x) := by
  cases x <;> rfl

theorem produce (b : Bool) (j : Nat) (w : Word) :
    relay.walk false false (data b j w)=(false,value b) := by
  induction j generalizing w with
  | zero =>
    rw [data,Weave.Machine.append,hot]
    dsimp only
    rw [silent,List.append_nil]
  | succ j ih =>
    cases w with
    | nil => exact hot _
    | cons x w =>
      rw [data,Weave.Machine.append,zero]
      dsimp only
      rw [ih]
      rfl

theorem steady (b : Bool) (j : Nat) (w : Word) (k : Nat) :
    Weave.state table (false,data b j w) (k+1)=(false,value b) := by
  rw [Four.table,Weave.Machine.simulated]
  induction k with
  | zero => exact produce _ _ _
  | succ k ih =>
    rw [Weave.Machine.state,ih]
    cases b <;> rfl

theorem terminal (b : Bool) (j : Nat) (w : Word) :
    Halts CTS.next CTS.halted (CTS.initial source (packet b j w)) ↔ b=false := by
  change Weave.Stops table (false,data b j w) ↔ _
  rw [Weave.terminal]
  constructor
  · rintro ⟨_|k,h⟩
    · change data b j w=[] at h
      have t := size b j w
      rw [h,List.length_nil] at t
      omega
    rw [steady] at h
    cases b <;> simp [value] at *
  intro h
  subst b
  exact ⟨1,by rw [steady];rfl⟩

def width (u : Word) := (Weave.middle (u.flatMap (table.write false))).length

theorem add (u v : Word) : width (u++v)=width u+width v := by
  rw [width,width,width,List.flatMap_append,Weave.middle,Weave.middle,Weave.middle,
    List.flatMap_append,List.length_append]

theorem small (x : Bool) : width (block false x)=56 := by cases x <;> rfl
theorem large (x : Bool) : width (block true x)=112 := by cases x <;> rfl

theorem background (w : Word) : width (cold w)=56*w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [cold,List.flatMap_cons,←cold,add,small,ih,List.length_cons]
    omega

theorem amount (b : Bool) (j : Nat) (w : Word) : width (data b j w)=112+56*w.length := by
  induction j generalizing w with
  | zero => rw [data,add,large,background]
  | succ j ih =>
    cases w with
    | nil => exact large _
    | cons x w =>
      rw [data,add,small,ih,List.length_cons]
      omega

def span (n : Nat) := 168+112*n

theorem rank (b : Bool) (j : Nat) (w : Word) :
    Station.horizon source (packet b j w) 1=span w.length := by
  let v := packet b j w
  have g : arrival source v 1=v.length :=
    (boundary source v 0).2.trans (Nat.zero_add _)
  have e : (line source v (arrival source v 1)).length=112+56*w.length := by
    rw [line,reached,Code.epoch]
    change (Code.pass (Weave.start table (false,data b j w))).tape.length=_
    rw [Weave.first]
    exact amount _ _ _
  change arrival source v (1+1)=_
  rw [(boundary source v 1).2,e,g,show v=Weave.input (data b j w) from rfl,Weave.length,size,span]
  omega

theorem generated (b : Bool) (j : Nat) (w : Word) :
    line source (packet b j w) (span w.length)=Weave.input (value b) := by
  rw [←rank b j w]
  exact (at_round table (data b j w) 1).trans
    (congrArg (fun s => Weave.input s.2) (steady b j w 0))

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Axis
