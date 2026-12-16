import Rule30.CopperLyreGenerations

/-! One board carries a chain of raw heads across as many generated passes as the input has letters, plus one. No head index or true-bit count is supplied to the installer or detector. -/
namespace Rule30.Copper.Lyre
open Rotor.Front.Pair.Compass
open Queue.Flare
open Queue.Flare.Drift
open Queue.Flare.Drift.Meet
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Center.Reverse (word)
set_option Elab.async false

variable {w u : Word} {k j i m D : Nat}

def bank (D : Nat) (w : Word) := Meet.code.row (zeros D++w)
def venue (d : Nat → Nat) : Encoding :=
  { Meet.code with data := fun w => Meet.code.data (zeros (d w.length)++w) }

def lane (D : Nat) (w : Word) (k : Nat) := D-start w k
def index (w : Word) (k j : Nat) := start w k+j+1

theorem railRead (e : w=zeros j++true::u) (fit : start w k≤D) (l : i≤j) :
    Matches (bank D w) w (lane D w k) (start w k+i) := by
  have t := sourceHead e k l
  have s := transmit D e
  by_cases b : i=j
  · rw [if_pos b] at t
    exact readFlag t (marked s (by omega) (by unfold lane;omega))
  rw [if_neg b] at t
  exact readLow t (ordinary s (by unfold lane;omega))

theorem railEffect (e : w=zeros j++true::u) (fit : start w k≤D) :
    let x := bank D w
    let r := lane D w k
    let t := index w k j
    Mark w (start w k+j) ∧ record x r t=150 ∧ pointValue x r t=true ∧
    (∀i<t,record x r i=124) ∧ Quiet (after x r t) ∧
    trial t<endTime (D+j+1) ∧ First (double (trace x 2)) (endTime (D+j+1)) := by
  have s := transmit D e
  have a : Mark w (start w k+j) := by
    simpa [Mark] using sourceHead e k (Nat.le_refl _)
  have b : D+j+1=lane D w k+index w k j := by unfold lane index;omega
  have t : 0<index w k j := by unfold index;omega
  exact ⟨a,marked s t b,s.high t b,fun i l => ordinary s (by omega),
    s.veto t b,by unfold trial endTime index;omega,s.arrives.first⟩

theorem cutLater (e : w=zeros j++true::u) (fit : start w m≤D) (g : k<m) :
    afterRecord (bank D w) (lane D w k) (index w k j) (lane D w m) (index w m j)=124 := by
  have h := limits e
  have h' := grow w _ _ (by omega) g
  exact cutRecord (transmit D e) (by unfold index;omega) (by unfold lane index;omega)
    (by unfold lane index;omega) (by unfold index;omega)

/-- The installer uses only the length to budget space for n+1 generated passes. -/
def budget (n : Nat) := 2^n*n
def long (w : Word) := (venue budget).row w

theorem fits (w : Word) (h : k≤w.length) : start w k≤budget w.length :=
  Nat.le_trans (limit w k).2.2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))

theorem repeated (e : w=zeros j++true::u) (h : k≤w.length) :
    let r := lane (budget w.length) w k
    let t := index w k j
    (∀i≤j,Matches (long w) w r (start w k+i)) ∧
    Mark w (start w k+j) ∧ record (long w) r t=150 ∧
    pointValue (long w) r t=true ∧ (∀i<t,record (long w) r i=124) ∧
    Quiet (after (long w) r t) ∧ trial t<endTime (budget w.length+j+1) ∧
    First (double (trace (long w) 2)) (endTime (budget w.length+j+1)) :=
  ⟨fun _ l => railRead e (fits w h) l,railEffect e (fits w h)⟩

theorem cascade (e : w=zeros j++true::u) (l : k<m) (h : m≤w.length) :
    let rail := lane (budget w.length) w
    let trialNo := fun n => index w n j
    trial (trialNo k)<trial (trialNo m) ∧
    record (long w) (rail m) (trialNo m)=150 ∧
    afterRecord (long w) (rail k) (trialNo k) (rail m) (trialNo m)=124 := by
  have t := limits e
  have f := grow w _ _ (by omega) l
  exact ⟨by dsimp only;unfold trial index;omega,(repeated e h).2.2.1,cutLater e (fits w h) l⟩

end Rule30.Copper.Lyre
