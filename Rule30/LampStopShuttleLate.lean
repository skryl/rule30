import Rule30.LampStopShuttleRows

/-!
Epoch three uses the moving register. Four separate marks in the
seventh register of a ticket are high exactly for the second ticket
in each pair of highs. All 28 padding sites lie in its next packet.
The observation schedule depends only on the number of tickets.
-/
namespace Rule30.LampStop.Shuttle
open Packet TritLatch TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 3800

def latePins : List (Fin 342) :=
  [327,325,324,323,319,318,317,315,
   314,328,313,312,311,310,309,305,
   331,304,303,301,300,299,298,297,
   296,337,295,291,290,289,287,286]

def pick (f : Fin 342 → Bool) := Window.trim (latePins.map f)
def panel (x : Row) (m k : Nat) :=
  pick (fun i => run x (216*(k+7)) (Loom.center m (k+7)-326+↑i.val))
def late (x : Row) (m k : Nat) : Nat → Word
  | 0 => []
  | n+1 => panel x m k ++ late x m (k+8) n
def final (x : Row) (m l : Nat) : Window.Config :=
  ⟨Weave.slot (Loom.sample x m (16*(l+1))),late x m 0 (2*(l+1))⟩
def body (p b : Bool) : Word := if b && !p then payload else []

theorem distinctLate : latePins.length=32 ∧ latePins.Nodup := by decide +kernel

private theorem chart : ∀ c s : Fin 3,
    pick (fun i => (Plan.Packed.join 1 326 (trit.command c) (trit.state s)).testBit i.val)=
      if s=2 then Weave.input payload else [] := by decide +kernel

private theorem test (p b : Bool) :
    (if trit.execute (stateBit p) ((instruction b).take 7)=2 then Weave.input payload else [])=
       Weave.input (body p b) := by cases p <;> cases b <;> decide +kernel

variable {x : Row} {m k : Nat} {p b : Bool} {w : Word}

theorem output (h : Loom.Trail x m k (stateBit p) (instruction b)) :
    panel x m k=Weave.input (body p b) := by
  have room := h.room
  rw [size] at room
  have u := h.read _ _ (List.take_append_drop 7 _).symm
  rw [List.length_take,size,Nat.min_eq_left (by decide)] at u
  obtain ⟨c,a⟩ := u.next (by omega)
  have q := a.append (b:=trit.state (trit.execute (stateBit p) ((instruction b).take 7)))
      (m:=16) (by
    rw [show Loom.center m (k+7)-326+↑(326:Nat)=Loom.center m (k+7) by omega]
    exact u.reg)
  rw [panel,←test,←chart c]
  exact congrArg pick (funext fun i => (q i.val i.isLt).symm)

private theorem piece (p b : Bool) (n : Nat) :
    (machine.walk true p (Lanes.ones (n+if b then 1 else 0))).2=
      body p b ++ (machine.walk true (change p b) (Lanes.ones n)).2 := by
  cases b
  · rfl
  rw [if_pos rfl,show Lanes.ones (n+1)=[true]++Lanes.ones n from rfl,
    Weave.Machine.append,show machine.walk true p [true]=(change p true,body p true) by
      cases p <;> rfl]

theorem complete (h : Loom.Trail x m k (stateBit p) (script w)) :
    late x m k w.length=Weave.input (machine.walk true p (Lanes.ones (w.count true))).2 := by
  induction w generalizing p k with
  | nil => rfl
  | cons b w ih =>
    rw [script,List.flatMap_cons,←script] at h
    obtain ⟨a,d⟩ := h.split
    rw [size,advance] at d
    rw [List.length_cons,late,output a,ih d,List.count_cons,
      show (if (b==true)=true then 1 else 0)=(if b then 1 else 0) by cases b <;> rfl,piece]
    simp only [Weave.input,List.flatMap_append]

theorem latePhase (bs : Word)
    (h : Loom.Trail x m 0 (stateBit true) (script (stream bs))) :
    Loom.sample x m (16*(bs.length+1))=parity bs := by
  have a := h.endState
  rw [cursor,extent,length,Nat.zero_add,show 8*(2*(bs.length+1))=16*(bs.length+1) by omega] at a
  exact a.phaseBit

theorem finish (bs : Word)
    (h : Loom.Trail x m 0 (stateBit true) (script (stream bs))) :
    final x m bs.length=Code.epoch (source bs) 3 := by
  have a := complete h
  rw [length,count,pairs] at a
  rw [final,latePhase _ h,a,third]
  rfl

theorem all (bs : Word) (e : Nat) (he : e≤3) :
    let x := code.row bs
    let m := width bs.length
    (if e=3 then final x m bs.length else projection (run x (age e)) m bs.length e)=
      iterateSource CTS.next (source bs) (Code.elapsed (source bs) e) := by
  rw [Code.source]
  dsimp only
  split
  · subst e;exact finish _ (loaded bs).split.1
  exact early _ (ready bs) _ (by omega)

end Rule30.LampStop.Shuttle
