import Rule30.CompassBellApertureSevenSoundCensusDivide

/-! A zero writes eight zeros in the first sweep. A one writes a
group in the second. The leading selector gets a spare zero-writing
slot, positioned by the parity of the remaining data. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Census
open SparseTag (Bits)
open Transfer (ones negate)

def quiet : Bits := [false,false,false,false]
def aux : Bits := [false,false,false,true,false,false,false,false]
def request (b : Bool) := if b then Z else aux
def requests (v : Bits) := v.flatMap request
def slot (b : Bool) := quiet++if b then A else quiet
def slots (v : Bits) := v.flatMap slot
def pad : Nat → Bits
  | 0 => []
  | n+1 => Z++pad n

def parity : Bits → Bool
  | [] => false
  | b::v => b ^^ parity v

def prelude (v : Bits) (b : Bool) := if parity v then [true,b] else [b,true]
def side (v : Bits) (b : Bool) := prelude v b++v
def data (v : Bits) (b : Bool) := b::v
def raw (v : Bits) (b : Bool) :=
  requests (side v b)++(slots (data v b++[true])++(quiet++D))
def length (n : Nat) := 8*(2*n+5)
def number (v : Bits) (b : Bool) := ones (data v b)+2
def zeros (v : Bits) (b : Bool) := ones (negate (data v b))
def ready (v : Bits) (b : Bool) := CTS.initial program (raw v b)

theorem widthAt (v : Bits) :
    (slots v).length=8*v.length ∧ (requests v).length=8*v.length := by
  induction v with
  | nil => exact ⟨rfl,rfl⟩
  | cons b v ih =>
    change (slot b++slots v).length=_ ∧ (request b++requests v).length=_
    rw [List.length_append,List.length_append,List.length_cons,ih.1,ih.2,
      show (slot b).length=8 by cases b <;> rfl,
      show (request b).length=8 by cases b <;> rfl];omega

theorem sideLength (v : Bits) (b : Bool) : (side v b).length=2+v.length := by
  rw [side,List.length_append,prelude]
  split <;> rfl

theorem full (v : Bits) (b : Bool) : (raw v b).length=length v.length := by
  rw [raw,List.length_append,List.length_append,(widthAt _).2,(widthAt _).1,sideLength,
    data,List.length_append,List.length_cons,show [true].length=1 from rfl,
    show (quiet++D).length=8 from rfl]
  unfold length;omega

theorem zero (x : Bits) : step (cfg 0 (quiet++x)) 4=cfg 4 x := by
  simp [step,cfg,program,CTS.next,iterateSource,quiet];rfl

theorem idle (x : Bits) : step (cfg 4 (quiet++x)) 4=cfg 0 x := by
  simp [step,cfg,program,CTS.next,iterateSource,quiet] <;> decide

theorem write (b : Bool) (x : Bits) :
    step (cfg 0 (slot b++x)) 8=cfg 0 (x++group b.toNat) := by
  cases b
  · rw [slot,show 8=4+4 from rfl,List.append_assoc,add,zero]
    change step (cfg 4 (quiet++x)) 4=cfg 0 (x++[])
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

theorem compose (m n : Nat) : pad (m+n)=pad m++pad n := by
  induction m with
  | zero => simp [pad]
  | succ m ih => rw [Nat.succ_add,pad,ih,pad,List.append_assoc]

theorem sizePad (n : Nat) : (pad n).length=8*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pad,List.length_append,ih,show Z.length=8 from rfl];omega

theorem empty (x : Bits) : step (cfg 0 (Z++x)) 8=cfg 0 x := by
  rw [show Z=quiet++quiet from rfl,List.append_assoc,show 8=4+4 from rfl,add,zero,idle]

theorem zeroWrite (b : Bool) (x : Bits) :
    step (cfg 0 (request b++x)) 8=cfg 0 (x++pad (!b).toNat) := by
  cases b
  · change step (cfg 0 (aux++x)) 8=cfg 0 (x++Z)
    simp [step,cfg,program,CTS.next,iterateSource,aux,Z];exact ⟨rfl,rfl⟩
  rw [request,if_pos rfl,empty,show pad (!true).toNat=[] from rfl,List.append_nil]

theorem requestAll (w x : Bits) :
    step (cfg 0 (requests w++x)) (8*w.length)=cfg 0 (x++pad (ones (negate w))) := by
  induction w generalizing x with
  | nil => simp [step,iterateSource,requests,pad,ones,negate]
  | cons b w ih =>
    change step (cfg 0 ((request b++requests w)++x)) _=_
    rw [List.append_assoc,List.length_cons,show 8*(w.length+1)=8+8*w.length by omega,
      add,zeroWrite,List.append_assoc,ih,show negate (b::w)=(!b)::negate w from rfl,
      ones,compose,List.append_assoc]

theorem drain (n : Nat) (x : Bits) : step (cfg 0 (pad n++x)) (8*n)=cfg 0 x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pad,List.append_assoc,show 8*(n+1)=8+8*n by omega,add,empty,ih]

end Rule30.Watched.Control.Seven.Edge.Sound.Census
