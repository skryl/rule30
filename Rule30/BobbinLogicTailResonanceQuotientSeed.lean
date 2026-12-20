import Rule30.BobbinLogicTailResonanceQuotientOrigin

/-! The five highs of the regenerated pilot replace the entire rear
of the quotient machine. Depending on the live population they leave
either no high or one ordinary register high. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Seed
open Action (rep)
open Drift (Sends convert realizes)
open Subst

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

def tile : Tape := [2,2,3,0,0,0]
def link := Drift.single [2,1,1,0,0,2,2,2,2,0,4,3,3,4,0,3,3,1,2,2,2,1,0,0,0,1,2,2,2,2,0,2,1,4,1,1,1,4,3,3,0,3,1]
def clock (b : Bool) : Tape :=
  if b then [4,2,4,4,4,4,4,1,3,1,4] else [4,1,2,0,4,0,0,1]
def answer (b : Bool) := (clock b).tail++[1]
def remnant (b : Bool) : Tape := if b then [1,3,1] else [3]

theorem adapt (b : Bool) : Sends (clock b) link (Launch.pulses b) [] := by
  apply Reel.sound;cases b <;> decide +kernel

theorem quotient (b : Bool) (n : Nat) :
    Sends (inlet b) (rep tile (count n b)) (path b) (rep (bulk b) n) := by
  have f : Sends (inlet b) (rep tile 5) (inlet b) (bulk b) := by
    apply Reel.sound;cases b <;> decide +kernel
  have d : Sends (inlet b) (rep tile (Ramp.label b)) (path b) [] := by
    apply Reel.sound;cases b <;> decide +kernel
  rw [count,rep.add,rep.mul]
  simpa only [List.append_nil] using Sends.join (Fifo.Scale.copies f n) d

theorem pilot (b : Bool) :
    Sends (path b) (Twice.head++Twice.small) (answer b) (remnant b) := by
  apply Reel.sound;cases b <;> decide +kernel

def left (f : Bool → Tape) := link++Ramp.block f++front
def stage (f : Bool → Tape) (m : Nat) :=
  State.mk 4 (left f ++rep tile m++(Twice.head++Twice.small))
def selected (f : Bool → Tape) (n : Nat) (b : Bool) :=
  State.mk 1 (f b++extra b++rep (bulk b) n++remnant b)

theorem choose (f : Bool → Tape) (n : Nat) (b : Bool) :
    turns (stage f (count n b)) (Launch.delay b)=selected f n b := by
  have z := Ramp.fire (b:=b) (k:=Ramp.label b) (by cases b <;> rfl) f
  change Sends (Launch.pulses b) _ _ _ at z
  have a := ((((adapt b).join z).join (enter b)).join (quotient b n)).join (pilot b)
  have k := Fifo.Scale.closes (p:=4) (q:=1) (i:=clock b)
    (a:=link++Ramp.block f++front++rep tile (count n b)++(Twice.head++Twice.small)) (by rw [a.1];cases b <;> rfl)
  rw [a.2,show (clock b).length=Launch.delay b by cases b <;> rfl] at k
  exact k

def route (b : Bool) : Tape :=
  if b then [2,3,1,1,0,2,1,4,4,2,3,4,4,4,4,3,3,1,3,4,4,4,3,3,2] else
    [2,4,4,0,1,0,3,1,1,2,4,4,1,0,4,4,1,3,4,4,4,4,4,4,4,4,3,3,3]
def entry (b : Bool) := (1 : Digit)::(route b).take ((route b).length-1)
def finish (b : Bool) : Digit := if b then 2 else 3
def code (g : Bool → Tape) (b : Bool) := convert (entry b) (before b) (g b)

theorem deposit (b : Bool) :
    Sends (track b) (remnant b) (route b) (Memory.data (Ramp.label b)) := by
  apply Reel.sound;cases b <;> decide +kernel

theorem update (g : Bool → Tape) (n : Nat) (b : Bool) :
    turns (selected (code g) n b) (track b).length=
      ⟨finish b,g b++Memory.data (n+Ramp.label b)⟩ := by
  have p : Sends (entry b) (code g b) (before b) (g b) :=
    realizes _ _ _ (by cases b <;> rfl)
  have z := (((p.join (shed b)).join (Fifo.Scale.copies (transform b) n))).join (deposit b)
  have k := Fifo.Scale.closes (p:=1) (q:=finish b) (i:=entry b)
    (a:=code g b++extra b++rep (bulk b) n++remnant b) (by rw [z.1];cases b <;> rfl)
  rw [z.2,List.append_nil,List.append_assoc (g b),
    show (entry b).length=(track b).length by cases b <;> rfl] at k
  rw [Memory.data,rep.add]
  exact k

theorem step (g : Bool → Tape) (n : Nat) (b : Bool) :
    turns (stage (code g) (count n b)) (duration b)=
      ⟨finish b,g b++Memory.data (n+Ramp.label b)⟩ := by
  rw [show duration b=Launch.delay b+(track b).length by cases b <;> rfl,turns.add,
    choose,update]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Seed
