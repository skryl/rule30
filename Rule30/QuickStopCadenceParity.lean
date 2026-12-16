import Rule30.QuickStopCadenceInputsEdit

/-! A three-rule cyclic tag system. Two site-3 samples select the raw read line and next contact. A bounded four-column window also decodes the whole queue. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Parity

abbrev Word := List Bool
abbrev Phase := Fin 3
def rule (p : Phase) : Word :=
  if p=0 then [false,false,true] else if p=1 then [false,true] else []
def table : CTS.Program := ⟨3,by decide,rule⟩
abbrev Cfg := CTS.Config table
def start (a b : Bool) : Cfg := CTS.initial table [a,b]
def cycle (p : Phase) : Cfg :=
  ⟨p,if p=0 then [true] else if p=1 then [false,false,true] else [false,true]⟩

def offset (p : Phase) := if p=0 then 2 else if p=1 then 6 else 1
def spacing (p : Phase) := if p=0 then 15 else if p=1 then 6 else 12
def rotate (p : Phase) : Phase := ⟨(p.val+1)%3,by omega⟩
def date (k : Nat) := 11*k+offset ⟨k%3,by omega⟩

abbrev Window := Nat → Nat → Bool

def clock (w : Window) : Phase :=
  if w 0 3 then if w 1 3 then 1 else 0 else 2

def sensor (p : Phase) := if p=0 then 30 else if p=1 then 27 else 29

def address (w : Window) (p : Phase) :=
  if p=0 then (w 0 30).toNat + 2*(w 0 27).toNat + 4*(w 1 27).toNat +
    8*(w 1 29).toNat + 16*(w 4 30).toNat
  else if p=1 then (w 0 27).toNat + 2*(w 0 29).toNat + 4*(w 1 29).toNat + 8*(w 2 27).toNat
  else (w 0 29).toNat + 2*(w 0 30).toNat + 4*(w 2 30).toNat + 8*(w 3 30).toNat

def lookup (p : Phase) (z : Nat) : Word :=
  if p=0 then match z with
  | 20 => [false,false]
  | 26 | 12 => [false,true]
  | 17 | 5 => [true]
  | 13 => [true,false]
  | 3 => [true,true]
  | 28 => [false,true,false,true]
  | 11 => [true,false,true]
  | 16 => [false,false,true]
  | _ => []
  else if p=1 then match z with
  | 2 => [false]
  | 11 => [true]
  | 8 | 0 => [false,false,true]
  | 6 => [false,false,false,true]
  | 15 => [true,false,false,true]
  | 9 => [true,false,true]
  | 4 => [false,true,false,false,true]
  | 12 => [false,true]
  | _ => []
  else match z with
  | 8 | 0 | 2 | 14 => [false,true]
  | 10 => [false,false,true]
  | 4 => [false,false,true,false,true]
  | 12 => [false,true,false,true]
  | 15 => [true,false,false,true]
  | 9 => [true]
  | _ => []

def head (w : Window) := w 0 (sensor (clock w))
def tape (w : Window) := lookup (clock w) (address w (clock w))
def append (w : Window) := if head w then rule (clock w) else []
def decode (w : Window) : Cfg := ⟨clock w,tape w⟩

def visible (w : Window) (c : Cfg) :=
  decide (clock w=c.phase) && decide (tape w=c.tape) &&
    decide (c.tape=[] ∨ head w=c.tape.headD false)

def scan (x : Row) (u : Nat) : Window := fun t i => run x (u+t) ↑i
def packed (z u : Nat) : Window := fun t i => (forward z (u+t)).testBit (i-1)

end Rule30.Quick.Stop.Free.Port.Cadence.Parity
