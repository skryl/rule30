import Rule30.WatchHeadEmitterScan

/-!
A four-bit classification tile and two interleaved tables.
The single active literal selects the bank for a zero classification
and exchanges the roles of the banks for a one. Both tables have
independently chosen entries of unbounded finite length.
-/
namespace Rule30.HeadEmitter
open HeadRom (Deck Source Counts read emit)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Ruler (frame)

structure Catalog where
  rules : Bool → Nat → Word
  marker : Nat
  mask : Fin 16
  input : Word

def source (p : Catalog) (u : Bool) : Source := ⟨p.rules u,p.input⟩
def record (p : Catalog) (u : Bool) := HeadRom.program (source p u) p.marker

def deck (p : Catalog) : Deck where
  length := 1+2*max (record p false).length (record p true).length
  get := fun i => if i=0 then p.mask else
    (record p (decide ((i-1)%2=1))).get ((i-1)/2)

def place (u : Bool) (i : Nat) := 1+2*i+u.toNat

def channel (u : Bool) (x : Row) : Row := fun j =>
  x (j + 402*(1+(j-711)/402+↑u.toNat))

def state (c : Bool) (p : Catalog) (j : Nat) (w : Word) := row c (deck p) j w
def signal (p : Catalog) (j : Nat) (w : Word) :=
  if w.head?=some true then p.mask.val.testBit (j%4) else false
def bank (c : Bool) (p : Catalog) (j : Nat) (w : Word) := c ^^ signal p j w
def output (c : Bool) (p : Catalog) (j : Nat) (w : Word) :=
  emit (source p (bank c p j w)) j w

theorem located (u : Bool) (i : Nat) (x : Row) :
    read (channel u x) i=read x (place u i) := by
  have a (k : Int) (lo : 1≤k) (hi : k≤2) :
      channel u x (HeadRom.mark i+k)=x (HeadRom.mark (place u i)+k) := by
    rw [channel]
    apply congrArg x
    unfold HeadRom.mark HeadRom.lane place
    omega
  rw [HeadRom.read,HeadRom.read,a 1 (by decide) (by decide),a 2 (by decide) (by decide)]

theorem entry (p : Catalog) (u : Bool) (i : Nat) :
    (deck p).get (place u i)=(record p u).get i := by
  unfold deck place
  dsimp only
  rw [if_neg (by omega),show (1+2*i+u.toNat-1)/2=i by cases u <;> simp [Bool.toNat] <;> omega]
  have z : decide ((1+2*i+u.toNat-1)%2=1)=u := by
    cases u
    · exact decide_eq_false (by simp [Bool.toNat] <;> omega)
    exact decide_eq_true (by simp [Bool.toNat] <;> omega)
  rw [z]

theorem within (p : Catalog) (u : Bool) (i : Nat) (h : i<(record p u).length) :
    place u i<(deck p).length := by
  unfold deck place
  dsimp only
  cases u <;> simp only [Bool.toNat_false,Bool.toNat_true] at * <;> omega

theorem control (c : Bool) (p : Catalog) (j : Nat) (w : Word) :
    read (state c p j w) 0=signal p j w := by
  rw [state,row,measured]
  change read (HeadRom.row (deck p) j w) 0=_
  rw [HeadRom.parallel _ _ _ _ (by unfold deck;dsimp;omega)]
  rfl

theorem arrival (c : Bool) (p : Catalog) (j : Nat) (w : Word) (t : Nat) :
    First (state c p j w) t ↔ t=wait (signal p j w) := by
  rw [←control c,state,row,moment]

theorem picked (c : Bool) (p : Catalog) (j : Nat) (w : Word) {t : Nat}
    (h : First (state c p j w) t) :
    select (frame (state c p j w) t)=bank c p j w := by
  rw [(arrival ..).mp h]
  exact choice c (deck p) (HeadRom.launch j w) _

theorem lookup (c : Bool) (p : Catalog) (j : Nat) (w : Word) (b u : Bool)
    (i : Nat) (h : i<(record p u).length) :
    read (channel u (frame (state c p j w) (wait b))) i=
      read (HeadRom.state (source p u) p.marker j w) i := by
  rw [located,state,row,program]
  change read (HeadRom.row (deck p) j w) (place u i)=read (HeadRom.row (record p u) j w) i
  rw [HeadRom.parallel _ _ _ _ (within p u i h),HeadRom.parallel _ _ _ _ h,
    HeadRom.answer,HeadRom.answer,entry]

theorem alarm (c : Bool) (p : Catalog) (j : Nat) (w : Word) :
    read (channel false (state c p j w)) 0=decide (w.head?=some true ∧ j%4=p.marker) := by
  have h := lookup c p j w false false 0 (by unfold record HeadRom.program;dsimp;omega)
  rw [show wait false=0 by rfl,Ruler.origin,HeadRom.alarm] at h
  exact h

end Rule30.HeadEmitter
