import Rule30.DoubleRelayBobbinTrackRetrySparseOnline

/-! One integer carries an elapsed count in strobe units. Before the
input boundary we provisionally place all appends at the current
rank. The low octal digits identify the rank and mode themselves. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse.Single
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

def address (t : Nat) :=
  if t%2=1 then address (t/8)+1 else 0
termination_by t
decreasing_by omega

def passed (t : Nat) : Bool :=
  if t%2=1 then decide (t%8=7) || passed (t/8) else false
termination_by t
decreasing_by omega

def credit (p : CTS.Program) (n : Nat) (f : Credit) :=
  f.base/(Queue.panel p).P+2^(3*n)*f.extension

def cursor (p : CTS.Program) (c : Reader.Cursor) := c.nominal/(Queue.panel p).P

def early (p : CTS.Program) (n t : Nat) : Credit :=
  ⟨(Queue.panel p).P*(t%2^(3*n)),t/2^(3*n),Reader.width (t/2^(3*n))⟩

def late (p : CTS.Program) (n t : Nat) : Reader.Cursor :=
  ⟨(Queue.panel p).P*t,3*n+Reader.width (t/2^(3*n))⟩

def save (p : CTS.Program) (n : Nat) : State → Nat
  | .before f => credit p n f
  | .after c => cursor p c

def load (p : CTS.Program) (t : Nat) : State :=
  if passed t then .after (late p (address t) t) else .before (early p (address t) t)

def turn (p : CTS.Program) (g t : Nat) (b : Bool × Bool) : Option Bool × Nat :=
  let n := address t
  let u := Sparse.turn p g n b (load p t)
  (u.1,save p (n+1) u.2)

end Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse.Single
