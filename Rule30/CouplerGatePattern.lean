import Rule30.CouplerGateMatch

/-! One finite raw pattern on any faithful head stream. The
observer keeps the phase modulo eight. No count of generations,
binary sweeps or controller commands occurs in the test. -/
namespace Rule30.Coupler.Gate
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine letter middle record clock)
open Track (machine)
open Return (table prog begin atStep)
set_option maxHeartbeats 450000
set_option maxRecDepth 7400
set_option Elab.async false
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (live)
variable {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
variable {P u : Word} {w : List α} {s : Nat → Bool}

def window (gap : Nat) (s : Nat → Bool) (j : Nat) :=
  (s (j+2) || s (j+3)) && (s (j+12) || s (j+13)) && !s (j+12+gap)

def reports (gap : Nat) (s : Nat → Bool) := ∃i,window gap s (8*i)=true

def rawHeads (P u : Word) (j : Nat) := (atStep P u j).headD false

def Reads (P u : Word) (s : Nat → Bool) :=
  ∀j,live (prog P) (Weave.input u) (j+1) → s j=rawHeads P u j

theorem seen (P u : Word) (j : Nat) : rawHeads P u j=true ↔ high P u j := by
  rw [rawHeads,high]
  cases atStep P u j <;> simp

theorem triggered (r : Reads P u s) {j : Nat} {b : Bool} (f : Beacon.Fires P u j b) :
    s j=b := by
  obtain ⟨v,h,_⟩ := f.2.2
  rw [r j f.1,rawHeads,h];rfl

theorem valid (r : Reads P u s) {j : Nat} (e : j%8=0)
    (l : live (prog P) (Weave.input u) (j+12+Beacon.offset a+1)) :
    window (Beacon.offset a) s j=true ↔ Marker P u j ∧ s (j+12+Beacon.offset a)=false := by
  have t : 1≤Beacon.offset a := by unfold Beacon.offset;omega
  have h (k : Nat) (z : k≤j+13) : s k=true ↔ high P u k := by
    rw [r k (fun i b => l i (by omega)),seen]
  simp only [window,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    h (j+2) (by omega),h (j+3) (by omega),h (j+12) (by omega),h (j+13) (by omega),
    Marker,hit,e,true_and]

theorem nonempty : a.program c≠[] := by
  rw [←List.length_pos_iff,Track.Alphabet.program_length]
  exact a.size_pos c

theorem endless (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (r : a.Represents c w u) (f : Beacon.Safe c w)
    (d : ¬Halts (Track.step c) (·=[]) w) : Endless (a.program c) u := by
  intro k e
  apply d
  apply (Track.bridge c (a.program c) (a.Represents c)
    (fun _ _ g => a.nonempty c g) (fun _ _ g => a.active c g)
    (fun _ _ g y => a.simulate c ne g y) f r (a.active c r)).mp
  exact ((machine (a.program c)).terminal _).mpr ⟨k,e⟩

theorem allLive (f : Endless P u) (j : Nat) :
    live (prog P) (Weave.input u) j := by
  intro i _ e
  have h : Weave.Stops (table P) (false,u) := ⟨i,e⟩
  obtain ⟨k,y⟩ := ((machine P).terminal _).mp h
  exact f k y

end Rule30.Coupler.Gate
