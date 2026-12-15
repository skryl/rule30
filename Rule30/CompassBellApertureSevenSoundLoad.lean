import Rule30.CompassBellApertureSevenSoundDivide

/-! Every binary data word loads, including the empty word.
Each data bit occupies a single fixed position in its own slot. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Population
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (state live)
open SparseTag (Bits)
open Transfer (ones)

def blank : Bits := [false,false,false,false]
def slot (b : Bool) := blank++if b then A else blank
def slots (w : Bits) := w.flatMap slot
def raw (w : Bits) := slots (true::true::w)++D
def number (w : Bits) := ones w+2
def length (n : Nat) := 8*(n+3)
def ready (w : Bits) := CTS.initial program (raw w)

theorem slotsLength (w : Bits) : (slots w).length=8*w.length := by
  induction w with
  | nil => rfl
  | cons b x ih =>
    change (slot b++slots x).length=_
    rw [List.length_append,show (slot b).length=8 by cases b <;> rfl,ih,List.length_cons];omega

theorem full (w : Bits) : (raw w).length=length w.length := by
  rw [raw,List.length_append,slotsLength,List.length_cons,List.length_cons,show D.length=8 from rfl]
  unfold length;omega

theorem zero (x : Bits) : step (cfg 0 (blank++x)) 4=cfg 4 x := by
  simp [step,cfg,program,CTS.next,iterateSource,blank];rfl

theorem idle (x : Bits) : step (cfg 4 (blank++x)) 4=cfg 0 x := by
  simp [step,cfg,program,CTS.next,iterateSource,blank] <;> decide

theorem write (b : Bool) (x : Bits) :
    step (cfg 0 (slot b++x)) 8=cfg 0 (x++group b.toNat) := by
  cases b
  · rw [slot,show 8=4+4 from rfl,List.append_assoc,add,zero]
    change step (cfg 4 (blank++x)) 4=cfg 0 (x++[])
    rw [idle,List.append_nil]
  rw [slot,List.append_assoc,show 8=4+4 from rfl,add,zero,if_pos rfl,second];rfl

theorem fill (w x : Bits) :
    step (cfg 0 (slots w++x)) (8*w.length)=cfg 0 (x++group (ones w)) := by
  induction w generalizing x with
  | nil => simp [step,iterateSource,slots,group,ones]
  | cons b w ih =>
    change step (cfg 0 ((slot b++slots w)++x)) _=_
    rw [List.append_assoc,List.length_cons,show 8*(w.length+1)=8+8*w.length by omega,
      add,write,List.append_assoc,ih,ones,join,List.append_assoc]

theorem loading (w : Bits) :
    step (ready w) (length w.length)=active (number w) := by
  change step (cfg 0 (slots (true::true::w)++D)) _=_
  have e : ones (true::true::w)=number w := by simp [ones,number];omega
  rw [show length w.length=8*(true::true::w).length+8 by simp [length];omega,add,fill,e,endEven]
  rfl

theorem range (w : Bits) : 2≤number w ∧ number w≤w.length+2 := by
  have := Transfer.both w
  unfold number;omega

theorem accepted (w : Bits) {d : Nat} (h : number w=2^d) :
    Stops (ready w) (length w.length+commands d) := by
  apply combine (full w)
  rw [loading,h];exact drained d

theorem rejected (w : Bits) (h : ¬Power (number w)) :
    Alive (ready w) ∧ Late (ready w) := by
  apply continues (full w)
  rw [loading]
  exact safe _ (by have := range w;omega) h

theorem decision (w : Bits) :
    Halts CTS.next CTS.halted (ready w) ↔ Power (number w) := by
  constructor
  · rintro ⟨i,h⟩
    exact Classical.byContradiction fun g => (rejected w g).1 i h
  rintro ⟨d,l⟩
  exact ⟨_,(accepted w l).1⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Population
