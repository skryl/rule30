import Rule30.WatchHeadRelayChange

/-!
All requested tap values now appear as actual writes at one
fixed ray. The cell immediately above the target is zero and the
next ray carries the control responsible for holding or toggling.
-/
namespace Rule30.HeadRelay
open Rotor.Front.Pair.Compass.Pulse (Word)
open Plan (Target)
open Counter (tap)
open Ruler (frame)
open HeadRom (Deck)

def depth (m : Nat) := HeadBeacon.gap (capacity m)
def pin (m : Nat) : Int := -↑(depth m)-2+↑(tap (slot m 0))
def gate (m : Nat) : Int := pin m-2
def switch (m : Nat) (x : Row) := frame x 1 (gate m)
def panel (p : Target) (d : Deck) (s i : Nat) :=
  frame (HeadBeacon.live (track p) d s) (delay (length p) i)

theorem room {m : Nat} (l : 0<m) : -↑(depth m)<pin m ∧ pin m< -5 := by
  have := HeadBeacon.tapBound (slot m 0)
  have := Fanout.tap_lt (selected l).1
  have := HeadBeacon.space (capacity m)
  unfold pin depth
  omega

theorem crossing {m i : Nat} {z : Word} (a : i<m) (l : z.length=capacity m) (u : Nat) :
    HeadBeacon.cell z (delay m i+u+1) (slot m i)=pin m-2*↑u := by
  rw [HeadBeacon.cell,HeadBeacon.tip,l,pin,depth,(mark a).1]
  omega

theorem inside (p : Target) (i : Nat) (a : i<length p) :
    slot (length p) i<(track p).length := by
  rw [trackLength]
  exact (selected a).1

theorem value (p : Target) (d : Deck) (s i : Nat) (a : i<length p)
    (u : Nat) (b : u≤1) :
    frame (panel p d s i) u (pin (length p)-2*↑u)=
      HeadBeacon.status (track p) (slot (length p) i) (delay (length p) i+u) := by
  have e := room (live p)
  have g : HeadBeacon.width (track p)=depth (length p)+4 := by
    rw [HeadBeacon.width,trackLength];rfl
  rw [panel,←Ruler.add,HeadBeacon.near _ _ _ _ _ (by omega) (by omega),
    ←crossing a (trackLength p),HeadBeacon.statusAt _ _ _ (inside p i a)]
  exact HeadBeacon.input _ (HeadEmitter.model false) _ _ (inside p i a)

theorem guard (p : Target) (d : Deck) (s i : Nat) (a : i<length p) :
    panel p d s i (pin (length p)-1)=false := by
  have e := room (live p)
  have g : HeadBeacon.width (track p)=depth (length p)+4 := by
    rw [HeadBeacon.width,trackLength];rfl
  have r := crossing a (trackLength p) 0
  simp only [Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero] at r
  rw [panel,HeadBeacon.near _ _ _ _ _ (by omega) (by omega),←r]
  exact HeadBeacon.low _ (HeadEmitter.model false) _ _ (inside p i a)

theorem controlAt (p : Target) (d : Deck) (s i : Nat) (a : i<length p) :
    panel p d s i (pin (length p))=
      HeadBeacon.status (track p) (slot (length p) i) (delay (length p) i) := by
  simpa only [Ruler.origin,Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    using value p d s i a 0 (by decide)

theorem programBit (p : Target) (d : Deck) (s i : Nat) (a : i<length p) :
    switch (length p) (panel p d s i)=bit p i := by
  rw [switch,gate,←instruction p i a]
  exact value p d s i a 1 (by decide)

theorem action (p : Target) (d : Deck) (s i : Nat) (a : i<length p) :
    let x := panel p d s i
    let m := length p
    switch m x=(x (gate m) ^^ x (pin m)) := by
  dsimp only
  rw [switch,show 1=0+1 by decide,HeadPilot.tick,Ruler.origin,
    show gate (length p)+1=pin (length p)-1 by unfold gate;omega,
    show gate (length p)+2=pin (length p) by unfold gate;omega,guard _ _ _ _ a]
  simp only [localRule,Bool.false_or]

theorem altered {p q : Target} {i : Nat} (e : length p=length q) (a : i<length p)
    (h : ∀ j<i,bit p j=bit q j) (b : bit p i≠bit q i)
    (d f : Deck) (s t : Nat) :
    let x := panel p d s i
    let y := panel q f t i
    let m := length p
    x (gate m)=y (gate m) ∧ x (pin m)≠y (pin m) ∧ switch m x≠switch m y := by
  have l : i<length q := by omega
  have r := controlAt q f t i l
  have g := action q f t i l
  have v := programBit q f t i l
  dsimp only at g ⊢
  rw [←e] at r g v
  have u : panel p d s i (pin (length p))≠panel q f t i (pin (length p)) := by
    rw [controlAt _ _ _ _ a,r]
    exact contraryAt e a h b _
  refine ⟨?_,u,by rwa [programBit _ _ _ _ a,v]⟩
  rw [←programBit p d s i a,←v,action _ _ _ _ a,g] at b
  exact (show ∀ a b c d : Bool,b≠d → (a ^^ b)≠(c ^^ d) → a=c by decide) _ _ _ _ u b

end Rule30.HeadRelay
