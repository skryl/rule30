import Rule30.CompassGrowthCounterRaceRelay

/-!
Launch by an ordinary DEC Y read on a moving discrepancy.
Both legal continuations have the *same* west and east at
launch. The single central bit selects between them. -/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
open Center.Reverse (word short)
open Quick.Seven.Library.Steer.Back (repair restore)
open ForwardLoom.Scale (detector)

def beacon : Row := fun i =>
  if i<6 then Queue.Flare.bit (246+i) else (42:Nat).testBit (i-6).toNat

theorem beaconHeld : Cancel.Held beacon 6 := by
  constructor
  · intro i hi
    rw [beacon,if_pos hi]
    apply Queue.Flare.same
    unfold Cancel.color
    omega
  decide +kernel

theorem beaconPins (i : Nat) :
    let w := run beacon (11*i)
    w 5=false ∧ w 6=false ∧ w 7=true := by
  have h := Cancel.Feedback.heldAfter beaconHeld (by decide) (11*i)
  rw [show (6+11*i)%11=6 by omega] at h
  have g := (by decide +kernel : ∀ v : Fin 512,(Cancel.limit 6).testBit v.val=true →
    v.val.testBit 0=false ∧ v.val.testBit 1=true) ⟨word (run beacon (11*i)) 6 9,short ..⟩ h.2
  dsimp only at g
  rw [Center.word_bit _ _ (by decide),Center.word_bit _ _ (by decide)] at g
  exact ⟨h.1 _ (by decide),g⟩

def base (m n : Nat) : Row := fun i => beacon (i-port m n+5)
def ray (m n : Nat) := port m n-↑(tick n)
def seed (m n : Nat) (b : Bool) := if b then
  Growth.replace (base m n) (ray m n) (!(base m n (ray m n))) else base m n
def contact (m n : Nat) (b : Bool) : Row := fun i =>
  if i<port m n then idle m n i else run (seed m n b) (tick n) i
def physical (m n : Nat) (b : Bool) :=
  repair (seed m n b) (tick n) (port m n-1) (contact m n b)

variable (m n : Nat) (b : Bool)

theorem translated (u : Nat) (i : Int) :
    run (base m n) u i=run beacon u (i-port m n+5) := by
  induction u generalizing i with
  | zero => rfl
  | succ u ih =>
    rw [run,run,step,step,ih,ih,ih,show i-1-port m n+5=i-port m n+5-1 by omega,
      show i+1-port m n+5=i-port m n+5+1 by omega]

theorem background (i : Nat) :
    let w := run (base m n) (11*i)
    w (port m n)=false ∧ w (port m n+1)=false ∧ w (port m n+2)=true := by
  dsimp only
  rw [translated,translated,translated,show port m n-port m n+5=5 by omega,
    show port m n+1-port m n+5=6 by omega,show port m n+2-port m n+5=7 by omega]
  exact beaconPins i

theorem differing : Rightmost (seed m n true) (base m n) (ray m n) := by
  constructor
  · simp [seed,Growth.replace]
  intro i hi
  simp [seed,Growth.replace,show i≠ray m n by omega]

theorem attached :
    run (physical m n b) (tick n)=contact m n b ∧
    ∀u≤tick n,∀i≥ray m n+↑u,run (physical m n b) u i=run (seed m n b) u i := by
  have z : ∀i>port m n-1,contact m n b i=run (seed m n b) (tick n) i := by
    intro i l
    rw [contact,if_neg (by omega)]
  exact ⟨(restore z).1,fun u h i l => (restore z).2 u h i (by unfold ray at l;omega)⟩

theorem ready : Fresh m n (run (physical m n b) (tick n)) := by
  rw [(attached m n b).1]
  intro i l
  exact if_pos l

theorem upper (u : Nat) (h : u≤tick n) (i : Int) (l : ray m n+↑u<i) :
    run (physical m n b) u i=run (base m n) u i := by
  rw [(attached m n b).2 u h i (by omega)]
  cases b with
  | false => rfl
  | true => exact ((differing m n).after u).2 _ l

theorem raw : run (physical m n b) (tick n) (port m n)=b := by
  have p := (background m n (2*n)).1
  rw [show 11*(2*n)=tick n by unfold tick;omega] at p
  have z : ray m n+↑(tick n)=port m n := by unfold ray;omega
  rw [(attached m n b).2 _ (by omega) _ (by omega)]
  cases b with
  | false => exact p
  | true =>
    have h := (differing m n).after (tick n)
    rw [z] at h
    have g := h.1
    rw [p] at g
    simpa using g

theorem interchange (c : Bool) :
    Growth.replace (run (physical m n b) (tick n)) (port m n) c=
      run (physical m n c) (tick n) := by
  funext i
  rw [Growth.replace]
  by_cases h : i=port m n
  · rw [if_pos h,h,raw]
  rw [if_neg h]
  by_cases l : i<port m n
  · rw [ready m n b i l,ready m n c i l]
  have g : ray m n+↑(tick n)<i := by unfold ray;omega
  rw [upper _ _ _ _ (by omega) _ g,upper _ _ _ _ (by omega) _ g]

theorem exact (a : n≤m) (u : Nat) :
    detector.fires (run (physical m n b) u) ↔ u=report m ∧ b=true := by
  rw [trace a (ready m n b),raw]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
