import Rule30.DoubleRelayReuseBand

/-!
Two independent writes to a single moving two-bit register.
At tick eleven the main digit is debited and a second digit to
the east computes a fresh sign. At tick thirteen the eastern
sign crosses a guarded interface. At tick forty the very same
main rays are debited according to that second sign.
-/

namespace Rule30.Two.Feedback.Five.OutPort.Reuse
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped
open Ruler

def shape (d : Digit) (q c : Bool) :=
  word d + (q.toNat+2)*2^22 + 2228868*2^24 + word 2*2^46 + (c.toNat+2)*2^68

def initial (d : Digit) (q c : Bool) : Band := ⟨70,shape d q c⟩
abbrev Loaded (x : Row) (d : Digit) (q c : Bool) := (initial d q c).Has x 0

def hi (d : Digit) := decide (2≤d.val)
def lo (d : Digit) := decide (d.val%2=1)
def debit (d : Digit) (q : Bool) : Digit := ⟨minus d q,by unfold minus;omega⟩

def east (x : Row) := 2*(x 50).toNat+(x 55).toNat

def repack (y : Row) (u : Digit) (e : Bool) :=
  put (put (put y 4 (hi u)) 9 (lo u)) 50 e

def issue (y : Row) (u : Digit) (e : Bool) := frame (repack y u e) 2

def first (d : Digit) (q c : Bool) := many ((initial d q c).after 2) 3

def second (d : Digit) (q c : Bool) (u : Digit) (e : Bool) :=
  (patch (patch (patch (first d q c) 4 (hi u)) 9 (lo u)) 50 e).after 2

def lastBand (d : Digit) (q c : Bool) (u : Digit) (e p : Bool) :=
  many (patch (second d q c u e) 46 p) 9

private theorem initTest (d : Digit) (q c : Bool) :
    let a := initial d q c
    a.Shows 4 (hi d) ∧ a.Shows 9 (lo d) ∧
    a.Shows 22 q ∧ a.Shows 23 true ∧ a.Shows 50 true ∧
    a.Shows 55 false ∧ a.Shows 68 c ∧ a.Shows 69 true := by
  decide +revert +kernel

private theorem firstTest (d : Digit) (q c : Bool) :
    let a := first d q c
    a.Shows 4 (hi (debit d q)) ∧ a.Shows 9 (lo (debit d q)) ∧
    a.Shows 50 (!c) := by
  decide +revert +kernel

private theorem secondTest (d : Digit) (q c : Bool) (u : Digit) (e : Bool) :
    let a := second d q c u e
    a.Shows 0 (hi u) ∧ a.Shows 1 true ∧ a.Shows 46 e ∧ a.Shows 47 true := by
  decide +revert +kernel

set_option maxHeartbeats 5000000 in
private theorem lastTest (d : Digit) (q c : Bool) (u : Digit) (e p : Bool) :
    let a := lastBand d q c u e p
    a.Shows 4 (hi (debit u p)) ∧ a.Shows 9 (lo (debit u p)) := by
  decide +revert +kernel

variable {x : Row} {d : Digit} {q c : Bool}

theorem readDigit {y : Row} {a : Digit} (h : y 4=hi a) (l : y 9=lo a) :
    digit y=a.val := by
  rw [digit,h,l]
  exact (show ∀ b : Digit, 2*(hi b).toNat+(lo b).toNat=b.val by decide +kernel) a

theorem Loaded.input (v : Loaded x d q c) :
    digit x=d.val ∧ x 22=q ∧ x 23=true ∧ east x=2 ∧ x 68=c ∧ x 69=true := by
  obtain ⟨a,b,f,g,h,i,j,k⟩ := initTest d q c
  refine ⟨readDigit (v.showBit a) (v.showBit b),v.showBit f,v.showBit g,?_,
    v.showBit j,v.showBit k⟩
  have e : x 50=true := v.showBit h
  have l : x 55=false := v.showBit i
  rw [east,e,l];rfl

private theorem eastPrefix (d : Digit) (q c : Bool) (i : Fin 24) :
    (shape d q c).testBit (46+i.val)=(word 2+(2+c.toNat)*2^22).testBit i.val := by
  decide +revert +kernel

private theorem eastBit (c : Bool) (v : Fin 256) :
    (Packet.evolve (Plan.Packed.join 1 24 (word 2+(2+c.toNat)*2^22) v.val) 11).testBit 9=c := by
  decide +revert +kernel

private theorem eastLow (v : Loaded x d q c) : frame x 11 55=c := by
  have r : Packet.Has x 46 24 (word 2+(2+c.toNat)*2^22) := by
    intro i hi
    rw [←eastPrefix d q c ⟨i,hi⟩]
    simpa using (v (46+i) (by change 46+i<70;omega)).symm
  let v : Fin 256 := ⟨Plan.Packed.pack (fun i => x (70+i)) 8,Plan.Packed.pack_lt _ _⟩
  have s : Packet.Has x 70 8 v.val := by intro i hi;simp [v,Plan.Packed.pack_bit,hi]
  have t := (r.append s).after (m:=10) 11 (by decide)
  exact (t 9 (by decide)).symm.trans (eastBit c v)

private theorem present {y : Row} {b : Band} {k : Nat} {u : Bool}
    (a : b.Has y 0) (e : b.Shows k u) : y ↑k=u := by
  have h := a.showBit e
  rw [Int.zero_add] at h
  exact h

set_option maxHeartbeats 2000000 in
theorem Loaded.written (v : Loaded x d q c) :
    let y := frame x 11
    y 4=hi (debit d q) ∧ y 9=lo (debit d q) ∧
    digit y=minus d q ∧ y 50=(!c) ∧ east y=2-c.toNat := by
  have a : (first d q c).Has (frame x 11) 0 := by
    rw [show 11=2+3*3 from rfl,Ruler.add]
    exact triples (v.run 2) 3
  obtain ⟨b,f,g⟩ := firstTest d q c
  have e : frame x 11 50=(!c) := present a g
  have l := eastLow v
  refine ⟨present a b,present a f,readDigit (present a b) (present a f),e,?_⟩
  rw [east,e,l];cases c <;> rfl

set_option maxHeartbeats 2000000 in
/-- Independent replacements of the stored main bits, the eastern
high bit, and its emitted command. The third replacement can be made
after the other edits have already propagated for two ticks. -/
theorem Loaded.control (v : Loaded x d q c) (u : Digit) (e p : Bool) :
    let z := issue (frame x 11) u e
    z 0=hi u ∧ z 1=true ∧ z 46=e ∧ z 47=true ∧
    digit (frame (put z 46 p) 27)=minus u p := by
  have a : (first d q c).Has (frame x 11) 0 := by
    rw [show 11=2+3*3 from rfl,Ruler.add]
    exact triples (v.run 2) 3
  have b : (second d q c u e).Has (issue (frame x 11) u e) 0 :=
    (patched (patched (patched a 4 (hi u)) 9 (lo u)) 50 e).run 2
  have f : (lastBand d q c u e p).Has (frame (put (issue (frame x 11) u e) 46 p) 27) 0 :=
    triples (patched b 46 p) 9
  obtain ⟨h,i,j,k⟩ := secondTest d q c u e
  obtain ⟨s,t⟩ := lastTest d q c u e p
  exact ⟨present b h,present b i,present b j,present b k,
    readDigit (present f s) (present f t)⟩

theorem Loaded.restore (v : Loaded x d q c) :
    issue (frame x 11) (debit d q) (!c)=frame x 13 := by
  obtain ⟨h,l,_,e,_⟩ := v.written
  rw [issue,repack,←h,←l,←e,putSelf,putSelf,putSelf,←Ruler.add]

theorem Loaded.twice (v : Loaded x d q c) :
    digit x=d.val ∧ digit (frame x 11)=minus d q ∧
    east x=2 ∧ east (frame x 11)=2-c.toNat ∧
    frame x 13 0=sign d q ∧ frame x 13 1=true ∧
    frame x 13 46=(!c) ∧ frame x 13 47=true ∧
    digit (frame x 40)=minus (debit d q) (!c) := by
  have f := v.control (debit d q) (!c) (!c)
  dsimp only at f
  rw [v.restore] at f
  obtain ⟨b,g,e,k,r⟩ := f
  rw [show put (frame x 13) 46 (!c)=frame x 13 from
    (congrArg (put (frame x 13) 46) e.symm).trans (putSelf _ _),←Ruler.add] at r
  exact ⟨v.input.1,v.written.2.2.1,v.input.2.2.2.1,v.written.2.2.2.2,b,g,e,k,r⟩

end Rule30.Two.Feedback.Five.OutPort.Reuse
