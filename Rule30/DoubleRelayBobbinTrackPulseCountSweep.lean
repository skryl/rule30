import Rule30.DoubleRelayBobbinTrackPulseCountMachine

/-! A generated packet is twice as long for a high second input.
Its only high, if any, occurs at offset 9 or 11. This instruction
appends one whole X record exclusively at offset 11. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
open Slot (Pair)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Bobbin (copies)
set_option Elab.async false
set_option maxRecDepth 4096

def record (q : Pair) : Word :=
  [false,q.1,false,q.2,false,!q.1,false,true] ++ zero 8

def born (q : Pair) : Word :=
  if q.2 then mark (9+2*q.1.toNat) ++ zero 16 else zero 16

def issued (q : Pair) : Word :=
  if q=(true,true) then double Cross.X else []

def input (w : List Pair) := w.flatMap record ++ mark 13
def queue (w : List Pair) := w.flatMap born ++ mark 15
def banks (w : List Pair) := w.flatMap issued ++ double (Cross.X ++ Cross.Y)
def hits (w : List Pair) := w.count (true,true)

abbrev origin : Code.Position program := ⟨0,by decide⟩
abbrev initial (w : Word) := CTS.initial program w
abbrev after (w : Word) (t : Nat) := iterateSource CTS.next (initial w) t

def Sweep (u v : Word) := Code.shift (p:=program) origin u.length=origin ∧
  Code.emit (p:=program) origin u=v

variable {u v r s : Word}

theorem Sweep.advance (g : Sweep u v) (r : Word) :
    after (u++r) u.length=initial (r++v) := by
  have a := Code.passBy (p:=program) origin u r
  rw [g.1,g.2] at a
  exact a

theorem Sweep.result (g : Sweep u v) : after u u.length=initial v := by
  simpa using g.advance []

theorem Sweep.combine (a : Sweep u v) (b : Sweep r s) : Sweep (u++r) (v++s) := by
  rw [Sweep,List.length_append,←Code.add,Eight.emit.append,a.1,a.2,b.1,b.2]
  exact ⟨rfl,rfl⟩

theorem many {f h : Pair → Word} (g : ∀q,Sweep (f q) (h q)) (w : List Pair) :
    Sweep (w.flatMap f) (w.flatMap h) := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons p w ih => exact (g p).combine ih

theorem first (q : Pair) : Sweep (record q) (born q) := by
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> unfold Sweep <;> decide +kernel

theorem second (q : Pair) : Sweep (born q) (issued q) := by
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> unfold Sweep <;> decide +kernel

theorem send (w : List Pair) : Sweep (input w) (queue w) :=
  (many first w).combine (by unfold Sweep;decide +kernel)

theorem collect (w : List Pair) : Sweep (queue w) (banks w) :=
  (many second w).combine (by unfold Sweep;decide +kernel)

theorem count (w : List Pair) :
    w.flatMap issued=double (copies Cross.X (hits w)) := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    simp only [List.flatMap_cons,ih,hits,List.count_cons]
    by_cases e : q=(true,true)
    · subst q
      simp [issued,copies,double,hits]
    simp [issued,e,hits]

theorem packed (w : List Pair) :
    initial (banks w)=lift (Cross.first Cross.cancel (Cross.pair (hits w+1) 1)) := by
  rw [banks,count]
  change initial _=initial (double (copies Cross.X (hits w+1)++copies Cross.Y 1))
  rw [ForwardLoom.Bobbin.copies.back,show copies Cross.Y 1=Cross.Y by rfl,List.append_assoc]
  simp only [double,List.flatMap_append]

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
