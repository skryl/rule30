import Rule30.LampStopPlateBoard

/-! At nine ticks a packet has written a raw X mark at a site
that was low for three ticks. Its effect on the same packet's
next display is gated by the live trit. All six combinations
of command and state admit arbitrary eastern continuations. -/
namespace Rule30.LampStop.Plate
open Packet TritLatch DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 420

def target (i : Bool) := if i then 232 else 273
def steps (i : Bool) := if i then 17 else 8
def room (i : Bool) := if i then 240 else 284
def elapsed (i : Bool) := 3*steps i+2
def initial (a : Bool) (s : Fin 3) := trit.prepend (enable a) (trit.state s)
def ink (a : Bool) (s : Fin 3) := evolve (initial a s) 9
def trial (a : Bool) (s : Fin 3) (edit : Bool) :=
  if edit then ink a s ^^^ 2^283 else ink a s
def middle (a : Bool) (s : Fin 3) (edit i : Bool) := evolve (trial a s edit) (3*steps i)
def output (a : Bool) (s : Fin 3) (edit i : Bool) := evolve (middle a s edit i) 2
def window (x : Row) (j : Int) (k : Nat) (b : Bool) :=
  let u := x (j+↑k)
  let v := x (j+44)
  TrackSpool.Window.trim ((if b then [v,u] else [u,v]) ++
    [x (j+50),x (j+55),x (j+64),x (j+98),x (j+118),x (j+132)])
def pins (a : Nat) (k : Nat) (v : Bool) : Bool :=
  a.testBit k==v && !(a.testBit 44 || a.testBit 50 || a.testBit 55 || a.testBit 64 ||
    a.testBit 98 || a.testBit 118 || a.testBit 132)

theorem inputCheck (a : Bool) (s : Fin 3) :
    check (ink a s) 328 342 (initial a s) (Sail.widths 342 (initial a s) 3)=true ∧
    pins (ink a s) 283 a=true := by
  decide +revert +kernel

theorem middleCheck (a : Bool) (s : Fin 3) (edit i : Bool) :
    check (middle a s edit i) (room i) 328 (trial a s edit)
      (Sail.widths 328 (trial a s edit) (steps i))=true := by
  decide +revert +kernel

theorem outputCheck (a : Bool) (s : Fin 3) (edit i : Bool) :
    pins (output a s edit i) (target i) ((a ^^ edit) && !high i s)=true := by
  decide +revert +kernel

theorem freshCheck (a : Bool) (s : Fin 3) (r : Fin 3) :
    (evolve (initial a s) (6+r.val)).testBit (286-r.val)=false := by
  decide +revert +kernel

variable {x : Row} {j : Int} {n data k : Nat} {v a : Bool} {s : Fin 3}

theorem project (h : Has x j n data) (g : pins data k v=true)
    (p : k<n) (l : 132<n) (b : Bool) :
    window x j k b=if v then Weave.letter b else [] := by
  simp only [pins,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',Bool.or_eq_false_iff] at g
  obtain ⟨e,⟨⟨⟨⟨⟨⟨f,r⟩,w⟩,z⟩,i⟩,u⟩,t⟩⟩ := g
  erw [window,←h k p,e,←h 44 (by omega),←h 50 (by omega),←h 55 (by omega),
    ←h 64 (by omega),←h 98 (by omega),←h 118 (by omega),←h 132 l,f,r,w,z,i,u,t]
  cases b <;> cases v <;> rfl

theorem prepared (h : Has x j 342 (initial a s)) :
    Has (run x 9) (j+9) 328 (ink a s) := by
  have q := h.checked (inputCheck a s).1
  rw [Sail.sizes] at q
  exact q

theorem fresh (h : Has x j 342 (initial a s)) :
    (∀ r : Fin 3,run x (6+r.val) (j+292)=false) ∧ run x 9 (j+292)=a := by
  constructor
  · intro r
    have t := r.isLt
    have q := (h.after (m:=287) (6+r.val) (by omega)) (286-r.val) (by omega)
    rw [freshCheck,show j+↑(6+r.val)+↑(286-r.val:Nat)=j+292 by omega] at q
    exact q.symm
  have e := (Bool.and_eq_true _ _).mp (inputCheck a s).2
  have q := prepared h 283 (by decide)
  rw [beq_iff_eq.mp e.1,show j+9+↑(283:Nat)=j+292 by omega] at q
  exact q.symm

end Rule30.LampStop.Plate
