import Rule30.DoubleRelayBobbinTrackRetrySparseCredit

/-! An online fixed-site reader with no width, command history or
preselected final visit. One transition takes two actual bits. It
updates external natural-number registers, never a copy of a row.
During the first pass the extension register can grow to the full
size of the pending appendants. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column column)
set_option Elab.async false

inductive State where
  | before (f : Credit)
  | after (c : Reader.Cursor)
  deriving DecidableEq, Repr

def zero := State.before ⟨0,0,0⟩

variable (p : CTS.Program) (g : Nat)
local notation "Q" => Queue.panel p

def pair (n : Nat) (C : Column) :=
  (C (tick p g (3*n+1)),C (tick p g (3*n+2)))

def trit (n : Nat) (b : Bool × Bool) (t : Nat) :=
  atSite p g (fun i => if i=tick p g (3*n+1) then b.1 else b.2) (3*n) t

theorem literal (n : Nat) (C : Column) (t : Nat) :
    trit p g n (pair p g n C) t=atSite p g C (3*n) t := by
  apply only_two
  · simp [pair]
  simp [pair,Nat.ne_of_gt (ordered p g n).1]

def runStep (n : Nat) (b : Bool × Bool) (c : Reader.Cursor) : Option Bool × State :=
  let h := trit p g n b c.nominal
  (h,.after (Reader.move Q (Reader.register p) (3*n) c h))

def turn (n : Nat) (b : Bool × Bool) : State → Option Bool × State
  | .after c => runStep p g n b c
  | .before f =>
    match trit p g n b f.base with
    | none => runStep p g n b (specialize p n f)
    | some bit => (some bit,.before (charge p (3*n) f bit))

def reg (C : Column) : Nat → State
  | 0 => zero
  | n+1 => (turn p g n (pair p g n C) (reg C n)).2

def answer (C : Column) (n : Nat) := (turn p g n (pair p g n C) (reg p g C n)).1

theorem depends {C D : Column} {n : Nat} (h : ∀i,i≤n → pair p g i C=pair p g i D) :
    reg p g C (n+1)=reg p g D (n+1) ∧ answer p g C n=answer p g D n := by
  induction n with
  | zero => simp only [answer,reg,h 0 (Nat.le_refl _),and_self]
  | succ n ih =>
    have q := (ih (fun i a => h i (by omega))).1
    have r (E : Column) : reg p g E (n+1+1)=
        (turn p g (n+1) (pair p g (n+1) E) (reg p g E (n+1))).2 := rfl
    rw [answer,answer,r C,r D,h _ (Nat.le_refl _),q]
    exact ⟨rfl,rfl⟩

variable (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => column (seat g X)

def Ready (n : Nat) : State → Prop
  | .before f => Live p w n f
  | .after c => c=actual p w n

theorem active (n : Nat) :
    runStep p g n (pair p g n F) (actual p w n)=
      ((tape p w n).head?,.after (actual p w (n+1))) := by
  simp only [runStep,literal]
  have h : atSite p g F (3*n) (actual p w n).nominal=(tape p w n).head? :=
    current p g w n
  rw [h,advance]

theorem driven {n : Nat} {s : State} (h : Ready p w n s) :
    let u := turn p g n (pair p g n F) s
    u.1=(tape p w n).head? ∧ Ready p w (n+1) u.2 := by
  cases s with
  | after c =>
    change c=_ at h
    subst c
    rw [turn,active]
    exact ⟨rfl,rfl⟩
  | before f =>
    change Live p w n f at h
    rw [turn,literal]
    cases z : atSite p g F (3*n) f.base with
    | some b =>
      obtain ⟨o,y⟩ := still_live p w h g z
      exact ⟨o.symm,y⟩
    | none =>
      have d := (original p w h g).symm.trans z
      rw [List.head?_eq_none_iff,List.drop_eq_nil_iff] at d
      have a := Nat.le_antisymm h.1 d
      have y : specialize p n f=actual p w n := by rw [show specialize p n=specialize p w.length by rw [a]];exact h.2.1
      dsimp only
      rw [y,active]
      exact ⟨rfl,rfl⟩

theorem ready (n : Nat) : Ready p w n (reg p g F n) := by
  induction n with
  | zero => exact start p w
  | succ n ih => exact (driven p g w ih).2

theorem online (n : Nat) : answer p g F n=(tape p w n).head? :=
  (driven p g w (ready p g w n)).1

end Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse
