import Rule30.QueueDialSoloResult

/-!
Two routes through the same unmodified 75-cell clock. The first
generated one is at command 8 or 9. The four moving cells at
offsets 0, 6, 16 and 17 are excluded from every clock test.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Branch
open Vote (Bits)

def bump (c : Bool) : Nat := if c then 0 else 86016
def tick (v : Bits) := Common.launch v+bump v.c
def date (v : Bits) := Solo.date v+bump v.c
def when (v w : Bits) := Solo.when v w+bump w.c
def residue (a b c : Bool) := tick ⟨a,b,c⟩%Common.span
def expected (b c : Bool) := 2^residue false b c ||| 2^residue true b c

def cells := Common.guardCells.filter fun i => i != 16
def template (b c : Bool) : Nat :=
  if c then Common.template b c
  else if b then 0x35f6f5ee5144d5a else 0x35f6f5ee5144d13

def key (v : Bits) : Nat :=
  if v.c then Solo.upperKey v
  else if v.a then (if v.b then 0xfe5 else 0x1c73)
  else (if v.b then 0x1720 else 0x1690)

def accepts (v : Bits) (q : Nat) :=
  if v.c then Solo.accepts v q
  else if v.a then (if v.b then q==13 || q==15 else q==9 || q==11)
  else (if v.b then q==4 || q==6 else q==1 || q==3)

def filtered (v : Bits) (t : Nat) :=
  (List.range 13).all fun j => Tall.inspect t j==(key v).testBit j

def carry (v : Bits) (n : Nat) := tick v%Common.span+Common.span*n
def good (z : Nat) (v : Bits) := Vote.cube.all fun w =>
  let r := when v w
  (accepts w (Solo.sample z r)==(r==date v)) &&
    (accepts w (Solo.sample z (r+Common.cycle))==(r==date v))

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

theorem visible (b c : Bool) :
    Common.times (template b c) cells=expected b c := by
  cases b <;> cases c <;> decide +kernel

theorem digits (a b c : Bool) :
    let t := residue a b c
    (Common.film 0).testBit t=(!(if c then a else a ^^ b)) ∧
    (Common.film 6).testBit t=(b ^^ c) ∧
    (Common.film 16).testBit t=c ∧ (Common.film 17).testBit t=c := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem calibrate : ∀a b c d : Bool,∀i:Fin 16,
    filtered ⟨a,b,c⟩ (carry ⟨d,b,c⟩ i.val)=
      (carry ⟨d,b,c⟩ i.val==(Solo.shift+tick ⟨a,b,c⟩)%Common.cycle) := by
  decide +kernel
private theorem c0 : good 0x6be71edf1afd6dba248 ⟨false,false,false⟩=true := by
  decide +kernel

private theorem c1 : good 0x6be4d16974dd513bd88 ⟨false,false,true⟩=true := by
  decide +kernel

private theorem c2 : good 0x6be71ec8a77517641e8 ⟨false,true,false⟩=true := by
  decide +kernel

private theorem c3 : good 0x6be4d17cba61ba36a48 ⟨false,true,true⟩=true := by
  decide +kernel

private theorem c4 : good 0x6be71edf48f38f1f438 ⟨true,false,false⟩=true := by
  decide +kernel

private theorem c5 : good 0x6be4d16900395fd9d38 ⟨true,false,true⟩=true := by
  decide +kernel

private theorem c6 : good 0x6be71ec8f94d0a5c1b8 ⟨true,true,false⟩=true := by
  decide +kernel

private theorem c7 : good 0x6be4d17cc02757e8a98 ⟨true,true,true⟩=true := by
  decide +kernel

theorem checked (v : Bits) : good (Solo.code v) v=true := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Branch
