import Rule30.WatchHeadBeaconDelay

/-!
The two nonnegative banks contain an end signal and two count
signals, all directly available at launch. Two near writes suffice
for a bank choice, with a copy at the distant edge. The selected
count bits can be used in order up to the first absent column.
-/
namespace Rule30.HeadBeacon
open Rotor.Front.Pair.Compass
open Pulse (Word)
open HeadRom (Deck read span End count)
open HeadEmitter (Catalog record channel place source deck)

def channelBit (n : Nat) (y : Row) (i : Nat) :=
  read y (1+(5*i+(if fresh n then 1 else 2)))

def transmit (x : Row) (B i : Nat) :=
  let n := ruler x B
  timingBit n (channelBit n (readout x B)) i

theorem wires (z : Word) (d : Deck) (j : Nat) (w : Word) :
    HeadRom.signals (row z d j w)=
      (w.isEmpty,decide (w.head?=some false),decide (w.head?=some true)) := by
  rw [HeadRom.signals,row,program _ _ _ _ (by decide),program _ _ _ _ (by decide),
    program _ _ _ _ (by decide)]
  exact HeadRom.wires d j w

theorem empty (z : Word) (d : Deck) (j : Nat) (w : Word) :
    row z d j w 12=w.isEmpty := congrArg Prod.fst (wires z d j w)

theorem lookup (z : Word) (p : Catalog) (j : Nat) (w : Word) (u : Bool)
    (i : Nat) (h : i<(record p u).length) :
    read (channel u (state z p j w)) i=read (HeadRom.state (source p u) p.marker j w) i := by
  rw [HeadEmitter.located,state,row,observed]
  change read (HeadRom.row (deck p) j w) (place u i)=read (HeadRom.row (record p u) j w) i
  rw [HeadRom.parallel _ _ _ _ (HeadEmitter.within p u i h),HeadRom.parallel _ _ _ _ h,
    HeadRom.answer,HeadRom.answer,HeadEmitter.entry]

theorem alarm (z : Word) (p : Catalog) (j : Nat) (w : Word) :
    read (channel false (state z p j w)) 0=decide (w.head?=some true ∧ j%4=p.marker) := by
  rw [lookup _ _ _ _ _ _ (by unfold record HeadRom.program;dsimp;omega),HeadRom.alarm]

theorem available (z : Word) (p : Catalog) (j : Nat) (w : Word) (a : 0<z.length)
    {B : Nat} (h : Span.covers (state z p j w) B)
    (i : Nat) (l : i≤1+5*span (output z p j w)) :
    read (readout (state z p j w) B) i=
      read (HeadRom.state (source p (bank z p j w)) p.marker j w) i := by
  rw [readout,picked _ _ _ _ a h]
  apply lookup
  have e : span (output z p j w)≤HeadRom.limit (source p (bank z p j w)) :=
    HeadRom.fits (source p (bank z p j w)) j w
  unfold record HeadRom.program HeadRom.boundary
  dsimp only
  omega

theorem endLine (z : Word) (p : Catalog) (j : Nat) (w : Word) (a : 0<z.length)
    {B : Nat} (h : Span.covers (state z p j w) B) :
    End (readout (state z p j w) B) (span (output z p j w)) :=
  HeadEmitter.endRead (available _ _ _ _ a h)
    (HeadRom.size (source p (bank z p j w)) p.marker j w)

theorem chosen (z : Word) (p : Catalog) (j : Nat) (b : Bool) (w : Word) (a : 0<z.length)
    {B : Nat} (h : Span.covers (state z p j (b::w)) B) (i : Nat)
    (l : i<span (output z p j (b::w))) :
    let x := state z p j (b::w)
    channelBit (ruler x B) (readout x B) i=(count w (output z p j (b::w))).testBit i := by
  dsimp only [channelBit]
  have e : fresh (ruler (state z p j (b::w)) B)=w.isEmpty := by
    rw [state,shape _ _ _ _ h,emptyAfter (padding z j)]
  let c := if w.isEmpty then 1 else 2
  have lo : 1≤c := by unfold c;split <;> decide
  have hi : c≤2 := by unfold c;split <;> decide
  have f := HeadEmitter.fieldRead (available _ _ _ _ a h) c hi
  have f := f.trans (HeadRom.chosen (source p (bank z p j (b::w))) p.marker j (b::w) c lo hi)
  have g := congrArg (fun m : Nat => m.testBit i) f
  dsimp only at g
  rw [HeadRom.field,Plan.Packed.pack_bit,decide_eq_true l,Bool.true_and] at g
  rw [e]
  refine g.trans ?_
  cases w <;> rfl

theorem emitted (z : Word) (p : Catalog) (j : Nat) (b : Bool) (w : Word) (a : 0<z.length)
    {B : Nat} (h : Span.covers (state z p j (b::w)) B) (i : Nat)
    (l : i<paste (ruler (state z p j (b::w)) B)+span (output z p j (b::w))) :
    transmit (state z p j (b::w)) B i=(wait z j b w (output z p j (b::w))).testBit i := by
  have s := shape z (deck p) j (b::w) h
  rw [transmit,bits,←s]
  change timingBit (ruler (state z p j (b::w)) B) _ _=
    timingBit (ruler (state z p j (b::w)) B) _ _
  unfold timingBit
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  exact chosen z p j b w a h (i-paste (ruler (state z p j (b::w)) B)) (by omega)

end Rule30.HeadBeacon
