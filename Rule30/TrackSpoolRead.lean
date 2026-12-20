import Rule30.TrackSpoolStock

/-! Complete scheduled projection. A vacant eight-bit X slot or a
vacant Y section is omitted. The Y widths are 12, 12 and 24. Pass
counts give a capacity, never a choice of which section to keep. -/
namespace Rule30.TrackSpool.Window
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Frame
set_option Elab.async false

abbrev Config := CTS.Config (Weave.program table)
abbrev X := Bool × Bool × Bool × Bool × Bool × Bool
abbrev Y := Bool × Bool × Bool × Bool × Bool

def trim (w : Word) := if w.contains true then w else []
def pad (i : Nat) : Int := 301+5*(i:Int)
def fill (x : Row) (j : Int) (i : Nat) := x (j+pad i)
def blank (_ : Nat) := false

def xHead (p : Nat → Bool) (n : Nat) (signals : X) : Config :=
  let (a,b,c,d,e,f) := signals
  let first := trim [e,p 1,p 2,p 3,p 4,p 5,p 6,p 7] ++
    trim [a,b,p 10,p 11,p 12,p 13,p 14,p 15]
  let more := trim [c,p 17,p 18,p 19,p 20,p 21,p 22,p 23] ++
    trim [p 24,d,p 26,p 27,p 28,p 29,p 30,p 31]
  ⟨Weave.slot f,first ++ if n=0 then [] else more⟩

def yHead (p : Nat → Bool) (cursor : Bool) (signals : Y) : Config :=
  let (a,b,c,d,e) := signals
  let first := trim [p 0,p 1,a,p 3,p 4,p 5,p 6,p 7,p 8,p 9,p 10,p 11]
  let next := trim [p 12,p 13,e,p 15,p 16,p 17,p 18,p 19,p 20,p 21,p 22,b]
  let more := trim [p 24,p 25,p 26,p 27,p 28,p 29,c,p 31,p 32,p 33,p 34,p 35,
      p 36,p 37,p 38,d,p 40,p 41,p 42,p 43,p 44,p 45,p 46,p 47]
  ⟨Weave.slot cursor,first ++ next ++ more⟩

def append (s : Config) (w : Word) : Config := ⟨s.phase,s.tape++w⟩
def readX (x : Row) (j : Int) (n : Nat) :=
  append (xHead (fill x j) n (xSites x j)) (tail x j false (n-1))
def readY (x : Row) (j : Int) (n : Nat) :=
  append (yHead (fill x j) (x (j+299)) (ySites x j)) (tail x j true n)
def formX (n : Nat) (w : X) :=
  append (xHead blank n w) (many (block false) (n-1))
def formY (n : Nat) (w : Y) :=
  append (yHead blank true w) (many (block true) n)

theorem separate {i k : Nat} (l : i<k) (m : k≤47) :
    299<pad i ∧ pad i<pad k ∧ pad k<600 := by unfold pad;omega

theorem vacant {x : Row} {j : Int} {y : Bool} (g : Stock x j y) : fill x j=blank := by
  funext i
  rw [fill,g _ (by unfold pad;omega),blank,value,decide_eq_false]
  cases y <;> simp only [phase,pad,Bool.false_eq_true,↓reduceIte] <;> omega

theorem xView {x : Row} {j : Int} {w : X} (g : Stock x j false)
    (h : xSites x j=w) (n : Nat) : readX x j n=formX n w := by
  rw [readX,h,vacant g,stockTail g];rfl

theorem yView {x : Row} {j : Int} {w : Y} (g : Stock x j true)
    (h : ySites x j=w) (n : Nat) : readY x j n=formY n w := by
  rw [readY,h,vacant g,stockTail g,g 299 (by decide)];rfl

def firstSignals : Frame → X
  | grow => (false,true,true,true,true,true)
  | stop => (true,false,true,true,true,true)
  | one => (false,false,true,true,true,true)
  | again => (false,false,false,false,true,true)

theorem firstSites (z : Int) (u : Frame) :
    xSites (before z u) (origin z u)=firstSignals u := by
  cases u
  case again =>
    rw [←next]
    simpa only [origin,shift,Int.natCast_zero,Int.add_zero,high,extra,firstSignals] using received z stop
  all_goals
    simp only [before,origin,shift,delay,run,Int.natCast_zero,Int.add_zero,xSites,
      start,Pulse.base,firstSignals]
    simp [high,low] <;> omega

theorem firstRead (z : Int) (u : Frame) (n : Nat) :
    readX (before z u) (origin z u) n=formX n (firstSignals u) :=
  xView (beforeStock _ _) (firstSites _ _) _

theorem generatedRead (z : Int) (u : Frame) (n : Nat) :
    readY (generated z u) (origin z u+367) n=
      formY n (true,high u,high u,high u,extra u) :=
  yView (generatedStock _ _) (generation _ _) _

theorem changedRead (z : Int) (u : Frame) (n : Nat) (a b c d : Bool) :
    readY (changed z u a b c d) (origin z u+367) n=formY n (true,a,b,c,d) := by
  apply yView (changedStock _ _ _ _ _ _)
  have h := generation z u
  simp only [ySites,Prod.mk.injEq] at h
  rw [changed,alter,h.1]

theorem replayRead (z : Int) (u : Frame) (n : Nat) (a b c d : Bool) :
    readX (replay z u a b c d) (origin z u+250) n=formX n (false,a,b,c,d,d) :=
  xView (replayStock _ _ _ _ _ _) (feedback _ _ _ _ _ _) _

theorem lastRead (z : Int) (u : Frame) (n : Nat) :
    readX (result z u) (origin z u+250) n=
      formX n (false,high u,high u,high u,extra u,extra u) := by
  rw [←natural,replayRead]

end Rule30.TrackSpool.Window
