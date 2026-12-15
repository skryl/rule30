import Rule30.CompassBellApertureSevenSoundPortTideCode

/-!
One balanced packet per source letter. The second bit selects
the receiver branch before the command data are read. A mark
produces three 0110 flags, with compensating bits for phase.
A dormant phase sends the entire input from the raw table.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide.Source
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Siren (Tape Cell plain)

def flag : Word := false::crest
def word (b : Bool) : Word := List.replicate 47 false++b::false::b::List.replicate 10 false

def block : Cell → Word
  | none => flag
  | some b => word b

def render : Tape → Word
  | [] => []
  | a::u => block a++render u

def serial (w : Word) := render (plain w)

theorem size (u : Tape) : (render u).length=60*u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    have v : (block b).length=60 := by cases b <;> rfl
    rw [render,List.length_append,v,ih,List.length_cons]
    omega

theorem length (w : Word) : (serial w).length=60*w.length := by
  simp [serial,size,plain]

theorem join (u v : Tape) : render (u++v)=render u++render v := by
  induction u <;> simp [render,List.append_assoc, *]

theorem first (b : Bool) (w : Word) :
    serial (b::w)=word b++serial w := rfl

variable (p : Plan.Target) (w : Word)

def writer := 60*p.prog.size-1

theorem last : writer p+1=60*p.prog.size := by
  have := p.prog.positive
  unfold writer
  omega

def rule (i : Fin (60*p.prog.size)) :=
  if i.val%60=47 then
    if i.val=60*p.mark.val+47 then flag else serial (p.prog.rules ⟨i.val/60,by omega⟩)
  else if i.val%60=1 ∨ i.val%60=2 then flag
  else if i.val=writer p then serial w else []

def source : Plan.Target where
  prog := ⟨60*p.prog.size,by have := p.prog.positive;omega,rule p w⟩
  mark := ⟨60*p.mark.val+47,by change 60*p.mark.val+47<60*p.prog.size;omega⟩
  width := 60*(p.width+w.length)
  expands := by have := p.expands;omega
  fits := by
    intro i
    have z : flag.length=60 := rfl
    have := p.expands
    change (rule p w i).length≤_
    rw [rule]
    split
    · split
      · omega
      rw [length]
      have := p.fits ⟨i.val/60,by omega⟩
      omega
    split
    · omega
    split
    · rw [length];omega
    simp

def build := 60*p.prog.size-3
def key := List.replicate (build p) false++[true,false,true]

theorem bootAddress : build p+2=writer p := by
  have := p.prog.positive
  unfold build writer
  omega

theorem dormant : Bell.emit (source p w) (build p) true=[] := by
  have z : (Bell.phase (source p w) (build p)).val=build p :=
    Nat.mod_eq_of_lt (by change build p<60*p.prog.size;have := last p;have := bootAddress p;omega)
  have := bootAddress p
  have := last p
  change rule p w (Bell.phase (source p w) (build p))=_
  rw [rule,if_neg (by rw [z];omega),if_neg (by rw [z];omega),if_neg (by rw [z];omega)]

theorem phase (j : Nat) :
    (Bell.phase (source p w) (60*j)).val=60*(Bell.phase p j).val :=
  Nat.mul_mod_mul_left _ _ _

theorem subphase (j k : Nat) (l : k<60) :
    (Bell.phase (source p w) (60*j+k)).val=60*(Bell.phase p j).val+k := by
  change (60*j+k)%(60*p.prog.size)=_
  rw [←Nat.mod_add_mod,Nat.mul_mod_mul_left]
  exact Nat.mod_eq_of_lt (by have := Nat.mod_lt j p.prog.positive;omega)

theorem secondary (j k : Nat) (l : k=1 ∨ k=2) :
    Bell.emit (source p w) (60*j+k) true=flag := by
  change rule p w (Bell.phase (source p w) (60*j+k))=_
  rw [rule,if_neg (by rw [subphase _ _ _ _ (by omega)];omega),
    if_pos (by rw [subphase _ _ _ _ (by omega)];omega)]

theorem silent (j k : Nat) (l : 2<k) (h : k<47) :
    Bell.emit (source p w) (60*j+k) true=[] := by
  change rule p w (Bell.phase (source p w) (60*j+k))=_
  rw [rule,if_neg (by rw [subphase _ _ _ _ (by omega)];omega),
    if_neg (by rw [subphase _ _ _ _ (by omega)];omega),
    if_neg (by rw [subphase _ _ _ _ (by omega)];have := last p;omega)]

theorem emit (j : Nat) (b : Bool) :
    Bell.emit (source p w) (60*j+47) b=render (Siren.active p j b) := by
  cases b with
  | false => rfl
  | true =>
    change rule p w (Bell.phase (source p w) (60*j+47))=_
    rw [rule,if_pos (by rw [subphase _ _ _ _ (by decide)];omega),Siren.active,if_pos rfl]
    by_cases e : Bell.phase p j=p.mark
    · rw [if_pos (by rw [subphase _ _ _ _ (by decide),e]),if_pos e];rfl
    have f : (Bell.phase p j).val≠p.mark.val := fun h => e (Fin.ext h)
    rw [if_neg (by rw [subphase _ _ _ _ (by decide)];omega),if_neg e]
    unfold serial
    congr 3
    apply Fin.ext
    dsimp
    rw [subphase _ _ _ _ (by decide)]
    omega

theorem inactive (j : Nat) (b : Bool) :
    Bell.emit (source p w) (60*j+49) b=[] := by
  cases b with
  | false => rfl
  | true =>
    change rule p w (Bell.phase (source p w) (60*j+49))=_
    rw [rule,if_neg (by rw [subphase _ _ _ _ (by decide)];omega),
      if_neg (by rw [subphase _ _ _ _ (by decide)];omega),
      if_neg (by rw [subphase _ _ _ _ (by decide)];have := last p;omega)]

theorem reads :
    (Bell.phase (source p w) (writer p)).val=writer p :=
  Nat.mod_eq_of_lt (by change writer p<60*p.prog.size;have := last p;omega)

theorem sends : Bell.emit (source p w) (writer p) true=serial w := by
  change rule p w (Bell.phase (source p w) (writer p))=_
  rw [rule,if_neg (by rw [reads];have := last p;omega),
    if_neg (by rw [reads];have := last p;omega),if_pos (reads p w)]

theorem before (i : Nat) (u : Word) (j : Nat) (q : Plan.Target) :
    Siren.after (Seal.state q j (List.replicate i false++u)) i=Seal.state q (j+i) u := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ,List.cons_append,show i+1=1+i by omega,Siren.add]
    rw [show ∀x : CTS.Config q.prog,Siren.after x 1=CTS.next x from fun _=>rfl,Siren.zero]
    rw [ih,Nat.add_assoc]

theorem waiting (i : Nat) (l : i≤build p) :
    Siren.after (CTS.initial (source p w).prog (key p)) i=
      Seal.state (source p w) i (List.replicate (build p-i) false++[true,false,true]) := by
  rw [Seal.begin,key,show build p=i+(build p-i) from (Nat.add_sub_of_le l).symm]
  rw [←List.replicate_append_replicate,List.append_assoc,before,Nat.zero_add]
  rw [show i+(build p-i)-i=build p-i by omega]

theorem charged :
    Siren.after (CTS.initial (source p w).prog (key p)) (writer p)=
      Seal.state (source p w) (writer p) [true] := by
  rw [←bootAddress,Siren.add,waiting p w _ (Nat.le_refl _),Nat.sub_self,
    List.replicate_zero,List.nil_append,Siren.after,iterateSource,Seal.consume,dormant,
    List.append_nil,iterateSource,Siren.zero,iterateSource]

theorem reset :
    Siren.after (CTS.initial (source p w).prog (key p)) (writer p+1)=
      Seal.state (source p w) 0 (serial w) := by
  rw [Siren.add,charged]
  rw [Siren.after,iterateSource,iterateSource,Seal.consume,sends,List.nil_append]
  have g : Bell.phase (source p w) (writer p+1)=Bell.phase (source p w) 0 := by
    apply Fin.ext
    change (writer p+1)%(60*p.prog.size)=0%(60*p.prog.size)
    rw [last,Nat.mod_self,Nat.zero_mod]
  rw [Seal.state,Seal.state,g]

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide.Source
