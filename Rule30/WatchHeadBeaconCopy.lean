import Rule30.WatchHeadBeaconStream

/-!
Correctness of the stream transformation. The last nonzero bit
of the measured half-width and its first two ones delimit the
three regions. The middle between pop and append is never read
for data.
-/
namespace Rule30.HeadBeacon.Stream
open Rotor.Front.Pair.Compass.Pulse (Word)

def layout (n r k : Nat) (u : Word) :=
  zeros r++true::(!n.testBit (r+1))::(!n.testBit (r+2))::(!n.testBit (r+3))::
    (!n.testBit (r+4))::(zeros (5*(k-1))++u)

theorem skipDelimiter {o r : Nat} (a : o<r) (w : Word) (p : Bool → Word) (m : Nat) :
    let f := (fields o r w).testBit
    scan p (slice f 0 (r+m))=zeros r++pop p (slice f r m) := by
  dsimp only
  have lo : slice (fields o r w).testBit 0 o=zeros o := by
    apply low
    intro i _ h
    rw [under a w _ (by omega),decide_eq_false (by omega)]
  have hi : slice (fields o r w).testBit (o+1) (r-o-1)=zeros (r-o-1) := by
    apply low
    intro i l h
    rw [under a w _ (by omega),decide_eq_false (by omega)]
  rw [show r+m=o+(r-o-1+m+1) by omega,splitAt,lo,Nat.zero_add,one,
    under a w o a,decide_eq_true rfl,splitAt,hi,show o+1+(r-o-1)=r by omega,pad _ _ _ _ a]

theorem fromWidth {o r : Nat} (a : o<r) (b : Bool) (w : Word) (p : Bool → Word) :
    let n := fields o r (b::w)
    scan p (binary n)=layout n r w.length (p (fresh n)) := by
  let n := fields o r (b::w)
  have h : n.log2+1=r+(5*w.length+4+5) := by rw [ceiling a,List.length_cons];omega
  change scan p (binary n)=layout n r _ _
  rw [binary,h,skipDelimiter a (b::w),one,one,one,one,one,startBit a,pop,
    tail _ _ w.length (size ..),layout,emptyAfter a]
  have l : decide (w.length=0)=w.isEmpty := by cases w <;> simp
  rw [l]

theorem copyBit {n r : Nat} (a : secondOne n=r) (f : Nat → Bool)
    (k : Nat) (lo : 0<k) (hi : k<5) :
    timingBit n f (r+k)=(!n.testBit (r+k)) := by
  simp only [timingBit,a,if_neg (by omega : ¬r+k<r),if_neg (by omega : r+k≠r),
    if_pos (by omega : r+k<r+5)]

theorem rest {n r : Nat} (a : secondOne n=r) (d : r+5≤paste n)
    (y : Row) (m : Nat) :
    slice (timingBit n (channelBit n y)) (paste n) m=columns y m (fresh n) := by
  apply List.ext_getElem
  · simp [columns,size]
  intro i lo _
  simp only [columns,slice,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.zero_add]
  simp only [timingBit,a,if_neg (by omega : ¬paste n+i<r),
    if_neg (by omega : paste n+i≠r),if_neg (by omega : ¬paste n+i<r+5),
    if_neg (by omega : ¬paste n+i<paste n),Nat.add_sub_cancel_left,channelBit]

theorem fromTime {o r : Nat} (a : o<r) (b : Bool) (w : Word) (y : Row) (m : Nat) :
    let n := fields o r (b::w)
    slice (timingBit n (channelBit n y)) 0 (paste n+m)=
      layout n r w.length (columns y m (fresh n)) := by
  let n := fields o r (b::w)
  let f := channelBit n y
  let k := 5*(w.length-1)
  have e : secondOne n=r := second a _
  have g : paste n=r+5+k := offset a _ _
  have lo : slice (timingBit n f) 0 r=zeros r := by
    apply low
    intro i _ h
    simp only [timingBit,e,if_pos (by omega : i<r)]
  have hi : slice (timingBit n f) (r+5) k=zeros k := by
    apply low
    intro i l h
    simp only [timingBit,e,if_neg (by omega : ¬i<r),if_neg (by omega : i≠r),
      if_neg (by omega : ¬i<r+5),if_pos (by omega : i<paste n)]
  have start : timingBit n f r=true := by simp [timingBit,e]
  change slice (timingBit n f) 0 (paste n+m)=layout n r _ _
  rw [splitAt,Nat.zero_add,rest e (by omega),g,
    splitAt _ 0 (r+5) k,Nat.zero_add,hi,splitAt,lo,Nat.zero_add,
    one,one,one,one,one,start,copyBit e f 1 (by decide) (by decide),
    copyBit e f 2 (by decide) (by decide),copyBit e f 3 (by decide) (by decide),
    copyBit e f 4 (by decide) (by decide),layout]
  simp [slice,List.append_assoc,k,n]

open Rotor.Front.Pair.Compass
open HeadEmitter (Catalog deck)
open HeadRom (span)

theorem exactly (z : Word) (p : Catalog) (j : Nat) (b : Bool) (w : Word)
    {B : Nat} (h : Span.covers (state z p j (b::w)) B) (m : Nat) :
    let x := state z p j (b::w)
    let n := ruler x B
    scan (columns (readout x B) m) (binary n)=slice (transmit x B) 0 (paste n+m) := by
  dsimp only
  have f (x : Row) : transmit x B=timingBit (ruler x B) (channelBit (ruler x B) (readout x B)) := rfl
  have e : ruler (state z p j (b::w)) B=fields (order z.length) (origin z j) (b::w) :=
    shape z (deck p) j (b::w) h
  rw [f,e,fromWidth (padding z j),fromTime (padding z j)]

def toNat (w : Word) := Plan.Packed.pack (fun i => w[i]?.getD false) w.length

theorem decode (f : Nat → Bool) (n : Nat) :
    toNat (slice f 0 n)=Plan.Packed.pack f n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [toNat,Plan.Packed.pack_bit,Plan.Packed.pack_bit,size]
  by_cases h : i<n
  · rw [List.getElem?_eq_getElem (by rw [size];exact h)]
    simp [slice]
  rw [decide_eq_false h];rfl

theorem step (z : Word) (p : Catalog) (j : Nat) (b : Bool) (w : Word) (a : 0<z.length)
    {B m : Nat} (h : Span.covers (state z p j (b::w)) B)
    (e : HeadRom.End (readout (state z p j (b::w)) B) m) :
    let x := state z p j (b::w)
    let t := toNat (scan (columns (readout x B) m) (binary (ruler x B)))
    32≤t ∧ Ruler.frame x t=state z p (j+1) (w++output z p j (b::w)) := by
  dsimp only
  rw [exactly _ _ _ _ _ h,decode,HeadRom.lengthUnique e (endLine _ _ _ _ a h),←duration,
    exactTime _ _ _ _ _ a h]
  exact ⟨(enough ..).1,transition ..⟩

end Rule30.HeadBeacon.Stream
