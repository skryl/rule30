import Rule30.DoubleRelayAdmissionSource

/-!
The four nonzero station labels carry the reversible pair.
A single zero label reports each high in the emitted payload.
At that position the high uniquely determines the returning pair.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission

def pack (z : Bits) : State := if z.2 then pending z.1 else if z.1 then 3 else 4
def unpack (q : State) : Bits := (Serial.symbol q,decide (q=1 ∨ q=2))
def swap (z : Bits) : Bits := (z.2,z.1)
def invert (c : Bool) (z : Bits) : Bits := (z.1 ^^ c,z.2)
def emit (i : Nat) (z : Bits) : State := if z=target i then 0 else pack z
def recover (i : Nat) (q : State) := if q=0 then target i else unpack q
def onPair (f : Bits → State) (q : State) := if q=0 then 0 else f (unpack q)
def exchange := onPair (fun z => pack (swap z))
def mix (c : Bool) := onPair (fun z => pack (invert c z))
def start := onPair (emit 0)
def after (i : Nat) (q : State) :=
  let z := recover i q
  if emit i z≠q then 0 else if i=5 then pack (next z) else emit (i+1) z

theorem unpacked (z : Bits) : unpack (pack z)=z := by cases z;decide +revert +kernel
theorem high (z : Bits) : Serial.symbol (pack z)=z.1 := by cases z;decide +revert +kernel
theorem nonzero (z : Bits) : pack z≠0 := by cases z;decide +revert +kernel
theorem decode (i : Nat) (z : Bits) : recover i (emit i z)=z := by
  rw [recover,emit]
  split
  · rename_i e;exact e.symm
  rw [if_neg (nonzero _),unpacked]

theorem pulse (i : Nat) (z : Bits) : emit i z=0 ↔ z=target i := by
  simp [emit,nonzero]

theorem swapped (z : Bits) : exchange (pack z)=pack (swap z) := by
  rw [exchange,onPair,if_neg (nonzero _),unpacked]

theorem mixed (c : Bool) (z : Bits) : mix c (pack z)=pack (invert c z) := by
  rw [mix,onPair,if_neg (nonzero _),unpacked]

theorem restore (c : Bool) (z : Bits) : invert c (invert c z)=z := by
  cases z;decide +revert +kernel

theorem output (i : Nat) (z : Bits) :
    after i (emit i z)=if i=5 then pack (next z) else emit (i+1) z := by
  simp [after,decode]

def entry (j : Nat) := 4*j+2
def begin (r : Nat) := 4*r+3
def turns (r : Nat) := 4*r+9
def bit (d : Word) (j : Nat) := d[j]?.getD false

def crossing (c : Bool) (z : Bits) (u : Nat) :=
  if u=1 then pack (invert c z) else if u=3 then pack (swap z) else pack z
def action (c : Bool) (u : Nat) := if u<2 then mix c else exchange

def code (d : Word) (z : Bits) (n : Nat) :=
  if n=0 then pack z else if n=1 then pack (swap z) else
  if n≤entry d.length then crossing (bit d ((n-2)/4)) z ((n-2)%4)
  else if n<turns d.length then emit (n-begin d.length) z else pack (next z)

def instruction (d : Word) (n : Nat) : State → State :=
  if n<2 then exchange else if n<entry d.length then action (bit d ((n-2)/4)) ((n-2)%4)
  else if n=entry d.length then start else after (n-begin d.length)

theorem atEntry (d : Word) (z : Bits) (j : Nat) (l : j≤d.length) :
    code d z (entry j)=pack z := by
  simp [code,entry,crossing,show 4*j+2≤4*d.length+2 by omega]

theorem across (d : Word) (z : Bits) (j u : Nat) (l : j<d.length) (v : u≤4) :
    code d z (entry j+u)=crossing (bit d j) z u := by
  by_cases e : u=4
  · rw [e,show entry j+4=entry (j+1) by unfold entry;omega,atEntry _ _ _ (by omega)]
    rfl
  unfold entry
  rw [code,if_neg (by omega),if_neg (by omega),if_pos (by unfold entry;omega),
    show (4*j+2+u-2)/4=j by omega,show (4*j+2+u-2)%4=u by omega]

theorem running (d : Word) (j u : Nat) (l : j<d.length) (v : u<4) :
    instruction d (entry j+u)=action (bit d j) u := by
  unfold entry
  rw [instruction,if_neg (by omega),if_pos (by unfold entry;omega),
    show (4*j+2+u-2)/4=j by omega,show (4*j+2+u-2)%4=u by omega]

theorem emitAt (d : Word) (z : Bits) (i : Nat) (l : i<6) :
    code d z (begin d.length+i)=emit i z := by
  unfold begin
  rw [code,if_neg (by omega),if_neg (by omega),if_neg (by unfold entry;omega),
    if_pos (by unfold turns;omega),show 4*d.length+3+i-(begin d.length)=i by unfold begin;omega]

theorem endAt (d : Word) (z : Bits) : code d z (turns d.length)=pack (next z) := by
  simp [code,turns,entry,show ¬4*d.length+9≤4*d.length+2 by omega]

theorem moves (c : Bool) (z : Bits) (u : Nat) (v : u<4) :
    action c u (crossing c z u)=crossing c z (u+1) := by
  have e : u=0 ∨ u=1 ∨ u=2 ∨ u=3 := by omega
  rcases e with rfl|rfl|rfl|rfl <;> simp [crossing,action,mixed,restore,swapped,swap]

theorem progress (d : Word) (z : Bits) (n : Nat) (l : n<turns d.length) :
    instruction d n (code d z n)=code d z (n+1) := by
  by_cases h : n<2
  · rw [instruction,if_pos h]
    have e : n=0 ∨ n=1 := by omega
    rcases e with rfl|rfl
    · exact swapped _
    rw [show 1+1=entry 0 by rfl,atEntry _ _ _ (by omega)]
    exact swapped (swap z)
  by_cases v : n<entry d.length
  · let j := (n-2)/4
    let u := (n-2)%4
    have a : j<d.length := by unfold j;unfold entry at v;omega
    have b : u<4 := by unfold u;omega
    rw [show n=entry j+u by unfold j u entry;omega,running _ _ _ a b,
      across _ _ _ _ a (by omega),Nat.add_assoc,across _ _ _ _ a (by omega)]
    exact moves _ _ _ b
  by_cases e : n=entry d.length
  · subst n
    rw [instruction,if_neg h,if_neg v,if_pos rfl,atEntry _ _ _ (Nat.le_refl _),
      show entry d.length+1=begin d.length+0 by unfold entry begin;omega,
      emitAt _ _ _ (by decide),start,onPair,if_neg (nonzero _),unpacked]
  let i := n-begin d.length
  have a : i<6 := by unfold i begin;unfold entry at v e;unfold turns at l;omega
  rw [instruction,if_neg h,if_neg v,if_neg e]
  change after i (code d z n)=_
  rw [show n=begin d.length+i by unfold i begin;unfold entry at e v;omega,
    emitAt _ _ _ a,output]
  split
  · rename_i t
    rw [show begin d.length+i+1=turns d.length by unfold begin turns;omega,endAt]
  rw [Nat.add_assoc,emitAt _ _ _ (by omega)]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission
