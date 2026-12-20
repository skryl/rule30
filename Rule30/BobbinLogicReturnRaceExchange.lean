import Rule30.BobbinLogicReturnRaceScriptResult

/-! Two independently supplied programs communicate a bit in
each direction. The bit is sent by a changed write phase and
selects the receiver's complete continuation. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Race.Exchange
open Drift (Sends Wait flat single)
set_option Elab.async false

def incoming := 4::rightSignal
def outgoing := rightSignal++[4]

def transmit (a : Bool) (w : Tape) :=
  if a then Drift.convert incoming outgoing w else Drift.deposit 6 w

def listenLeft (f : Bool → Tape) := single (Dual.mix (f false) (f true))
def listenRight (f : Bool → Tape) := Dual.mix (single (f false)) (single (f true))

def pair (u v : Tape) : State := ⟨4,u++v⟩

theorem pulse (w : Tape) : Sends incoming (transmit true w) outgoing w :=
  Drift.realizes _ _ _ rfl

theorem silence (w : Tape) : Wait 6 (transmit false w) w :=
  Drift.deposit_ok _ _

theorem westOff (f : Bool → Tape) : Wait 6 (listenLeft f) (f false) :=
  Sends.thenRun (Drift.single_ok _) (Dual.idle ..)

theorem westOn (f : Bool → Tape) : Sends incoming (listenLeft f) incoming (f true) :=
  Sends.thenRun (Drift.single_ok _) (Dual.fired ..)

theorem eastOff (f : Bool → Tape) : Wait 6 (listenRight f) (f false) :=
  Sends.thenRun (Dual.idle ..) (Drift.single_ok _)

theorem eastOn (f : Bool → Tape) : Sends outgoing (listenRight f) outgoing (f true) :=
  Sends.thenRun (Dual.fired ..) (Drift.single_ok _)

theorem finish {u v s t : Tape} (h : Sends s u t v)
    (e : 4::t=s++[4]) (l : s.length=6) : turns ⟨4,u⟩ 6=⟨4,v⟩ := by
  have z := Scale.closes (p:=4) (q:=4) (i:=s) (a:=u) (by rw [h.1,e])
  rw [l,h.2] at z
  exact z

theorem request (a : Bool) (w : Tape) (f : Bool → Tape) :
    turns (pair (transmit a w) (listenRight f)) 6=pair w (f a) := by
  cases a
  · exact finish ((silence w).join (eastOff f)) rfl rfl
  exact finish ((pulse w).join (eastOn f)) rfl rfl

theorem reply (a : Bool) (w : Tape) (f : Bool → Tape) :
    turns (pair (listenLeft f) (transmit a w)) 6=pair (f a) w := by
  cases a
  · exact finish ((westOff f).join (silence w)) rfl rfl
  exact finish ((westOn f).join (pulse w)) rfl rfl

theorem both (a : Bool) (f g : Bool → Tape) (b : Bool → Bool) :
    turns (pair (transmit a (listenLeft f))
      (listenRight fun i => transmit (b i) (g i))) 12=pair (f (b a)) (g a) := by
  rw [show 12=6+6 by rfl,turns.add,request,reply]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Race.Exchange
