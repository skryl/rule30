import Rule30.TrackPrismCursor

namespace Rule30.TrackPrism
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)

def point (u : Word) (a d : Nat) : Nat × Int :=
  (a+delay d,origin u a-↑d+↑(delay d))

def reaches (x y : Nat × Int) :=
  x.1<y.1 ∧ x.2+↑x.1≤y.2+↑y.1 ∧ y.2-↑y.1≤x.2-↑x.1

theorem future (u : Word) {a b d e : Nat} (h : a<b) (l : d≤e) :
    reaches (point u a d) (point u b e) := by
  simp only [point,reaches,origin,delay];omega

theorem choice (u : Word) (j : Nat) :
    choose u j*2^j=5*2^j ∨ choose u j*2^j=7*2^j := by
  unfold choose;split <;> simp

variable {u v : Word} {P : CTS.Program}

theorem independent (h : u≠[]) (g : v≠[]) (j : Nat) : choose u j=choose v j := by
  have x := TrackPost.fixedDepth h g (j+2)
  rw [choose,choose,sample,sample,TrackNext.folded,TrackNext.folded,
    TrackPost.fixedRay h g,x]

def first (u : Word) (s : Cursor P) :=
  point u (s.age+2^s.front) (depth u (s.front+1))

def last (u : Word) (s : Cursor P) :=
  point u (s.age+choose u s.front*2^s.front) (depth u (s.front+2))

theorem rawSamples (u : Word) (s : Cursor P) :
    head u s=run (input u) (first u s).1 (first u s).2 ∧
    done u s=run (input u) (last u s).1 (last u s).2 := ⟨rfl,rfl⟩

theorem ordered (u : Word) (s : Cursor P) : reaches (first u s) (last u s) := by
  have b := choice u s.front
  have f := Nat.two_pow_pos s.front
  exact future u (by omega) (Nat.le_of_lt (TrackStripe.growing u (by omega)))

theorem later (u : Word) (s : Cursor P) :
    reaches (last u s) (first u (advance u s)) := by
  have b := choice u s.front
  have f := Nat.two_pow_pos s.front
  apply future
  · simp only [advance,Nat.pow_add,show (2:Nat)^3=8 by rfl];omega
  exact Nat.le_of_lt (TrackStripe.growing u (by simp only [advance];omega))

theorem beforeLamp (u : Word) (s : Cursor P) :
    reaches (point u (2*2^s.front) (depth u (s.front+2))) (last u s) := by
  have b := choice u s.front
  have f := Nat.two_pow_pos s.front
  exact future u (by omega) (Nat.le_refl _)

end Rule30.TrackPrism
