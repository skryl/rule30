import Rule30.CompassQueueFlareWave
import Rule30.Simulation

/-! A stationary raw receiver on the period-143 background. An
eleven-tick wait either restores the input for another wait or
produces a high on a single physical cell. A guarded high starts
a front independently of every subsequent input. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver
open Queue.Flare
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

def start (d : Nat) : Int := 12+13*d
def port (d : Nat) := start d+2
def delay (d : Nat) := 26*(d+1)

def detector : Detector := ⟨-2,[false,false,true,true],by decide⟩

theorem detector.read (x : Row) : detector.fires x ↔ lit x := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩,h ⟨3,by decide⟩⟩
  rintro ⟨a,b,c,d⟩ ⟨i,hi⟩
  change i<4 at hi
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  exact d

/-- All words allowed at the 11-tick checkpoints. -/
def Open (x : Row) (d : Nat) := Band x (start d) 24 5 0xc4c0c4c0

def Guard (x : Row) (d : Nat) :=
  x (port d+1)=true ∨ x (port d+2)=true ∨ x (start d)=true

private def hold : Nat → Nat
  | 0 => 0x4000400
  | 1 => 0x8000800
  | 2 => 0x1000100
  | 3 => 0x10001000
  | 4 => 0x400040
  | 5 => 0x4040400
  | 6 => 0x88000800
  | 7 => 0x2000202
  | 8 => 0x80088008
  | 9 => 0x20220022
  | 10 => 0x14141014
  | _ => 0xc0c084c0

private def send : Nat → Nat
  | 0 => 0xc0c0c080
  | 1 => 0x40084
  | 2 => 0x41400140
  | 3 => 0x18081808
  | 4 => 0x11900190
  | 5 => 0xa181a180
  | 6 => 0x2060404
  | 7 => 0xc0c04000
  | _ => 0x50005

private def draw : Nat → Nat
  | 0 => 0
  | 6 => 2
  | 7 => 3
  | 8 => 3
  | _ => 1

private def phaseAt (t : Nat) : Int := 24+39*t-draw t
private def slide (t : Nat) := decide (draw t<draw (t+1))

private theorem pauses (t : Fin 11) :
    Valid (24+39*↑t.val) false 5 (hold t.val) (hold (t.val+1)) := by
  decide +revert +kernel

private theorem moves (t : Fin 8) :
    (draw (t.val+1):Int)=draw t.val+back (slide t.val) ∧
    Valid (phaseAt t.val) (slide t.val) 5 (send t.val) (send (t.val+1)) := by
  decide +revert +kernel

variable {x : Row} {d : Nat}

private theorem flag (x : Row) (d : Nat) :
    (word x (start d) 5).testBit 2=x (port d) :=
  word_bit _ _ (by decide)

theorem opened (base : Base x (port d) 26) (guard : x (port d+1)=true) : Open x d := by
  have bits (w : Fin 32) : w.val.testBit 0=false → w.val.testBit 1=true →
      w.val.testBit 3=true → (0xc4c0c4c0:Nat).testBit w.val=true := by
    decide +revert +kernel
  constructor
  · intro i hi
    rw [base i (by unfold port;omega),show 26+(i-port d)=24+(i-start d) by unfold port;omega]
  apply bits ⟨word x (start d) 5,short ..⟩
  · rw [word_bit _ _ (by decide),base _ (by unfold port;omega),
      show 26+(start d+↑(0:Nat)-port d)=24 by unfold port;omega]
    decide
  · rw [word_bit _ _ (by decide),base _ (by unfold port;omega),
      show 26+(start d+↑(1:Nat)-port d)=25 by unfold port;omega]
    decide
  rw [word_bit _ _ (by decide),show start d+↑(3:Nat)=port d+1 by unfold port;omega]
  exact guard

private theorem resting (s : Open x d) (off : x (port d)=false) (t : Nat) (hi : t≤11) :
    Band (run x t) (start d) (24+39*t) 5 (hold t) := by
  induction t with
  | zero =>
    have a (v : Fin 32) :
        (0xc4c0c4c0:Nat).testBit v.val=true → v.val.testBit 2=false →
        (hold 0).testBit v.val=true := by decide +revert +kernel
    exact ⟨s.1,a ⟨word x (start d) 5,short ..⟩ s.2 ((flag x d).trans off)⟩
  | succ t ih =>
    have a := (ih (by omega)).next (pauses ⟨t,by omega⟩)
    rw [show back false=0 by rfl,Int.sub_zero,Int.sub_zero,
      show (24:Int)+39*t+39=24+39*↑(t+1:Nat) by omega] at a
    exact a

theorem Open.context (s : Open x d) (off : x (port d)=false) (t : Nat) (hi : t≤11) :
    Base (run x t) (start d) (24+39*t) := (resting s off t hi).1

theorem Open.again (s : Open x d) (off : x (port d)=false) : Open (run x 11) d := by
  have a := (resting s off 11 (by decide)).phase (r:=24) (by decide)
  have b (v : Fin 32) :
      (hold 11).testBit v.val=true → (0xc4c0c4c0:Nat).testBit v.val=true := by
    decide +revert +kernel
  exact ⟨a.1,b ⟨word (run x 11) (start d) 5,short ..⟩ a.2⟩

theorem Open.dark (s : Open x d) (off : x (port d)=false) (t : Nat) (hi : t<11) :
    ¬lit (run x t) :=
  (resting s off t (by omega)).1.quiet (by unfold start;omega) (by unfold start;omega)

private theorem flight (s : Open x d) (on : x (port d)=true) (g : Guard x d)
    (t : Nat) (hi : t≤8) :
    Band (run x t) (start d-draw t) (phaseAt t) 5 (send t) := by
  induction t with
  | zero =>
    have a (v : Fin 32) : (0xc4c0c4c0:Nat).testBit v.val=true → v.val.testBit 2=true →
        (v.val.testBit 3=true ∨ v.val.testBit 4=true ∨ v.val.testBit 0=true) →
        (send 0).testBit v.val=true := by decide +revert +kernel
    rw [run,show draw 0=0 by rfl,Int.natCast_zero,Int.sub_zero,show phaseAt 0=24 by decide]
    refine ⟨s.1,a ⟨word x (start d) 5,short ..⟩ s.2 ((flag _ _).trans on) ?_⟩
    rw [word_bit _ _ (by decide),word_bit _ _ (by decide),word_bit _ _ (by decide),
      show start d+↑(3:Nat)=port d+1 by unfold port;omega,
      show start d+↑(4:Nat)=port d+2 by unfold port;omega,Int.natCast_zero,Int.add_zero]
    exact g
  | succ t ih =>
    obtain ⟨a,b⟩ := moves ⟨t,by omega⟩
    have e := (ih (by omega)).next b
    dsimp only at a e
    rw [show start d-draw t-back (slide t)=start d-draw (t+1) by omega,
      show phaseAt t+39-back (slide t)=phaseAt (t+1) by unfold phaseAt;omega] at e
    exact e

theorem Open.launch (s : Open x d) (on : x (port d)=true) (g : Guard x d) :
    Wave (run x 8) (site (d+1)) 26 := by
  have e := flight s on g 8 (by decide)
  rw [Wave,show center (site (d+1)) 26=start d-draw 8 by
    rw [show draw 8=3 by decide];unfold center site start;omega]
  have z (v : Fin 32) : (send 8).testBit v.val=true →
      (Queue.Flare.flight (26%26)).testBit v.val=true := by decide +revert +kernel
  exact ⟨e.1.phase (by decide),z ⟨word (run x 8) (start d-draw 8) 5,short ..⟩ e.2⟩

theorem Open.alarm (s : Open x d) (on : x (port d)=true) (g : Guard x d) :
    first x (delay d) := by
  rw [show delay d=8+(flightTime (d+1)-26) by unfold delay flightTime;omega]
  apply first.shift ((s.launch on g).signal (by unfold flightTime;omega))
  intro t hi
  have lim (r : Fin 8) : draw r.val≤3 := by decide +revert +kernel
  have l := lim ⟨t,hi⟩
  dsimp only at l
  exact (flight s on g t (by omega)).1.quiet (by unfold start;omega)
    (by unfold start phaseAt;omega)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver
