import Rule30.CompassDuoProbe

/-!
The entire nonempty write has a certified path with no double
origin event. It begins and ends with the duplicate in place.
An empty write introduces no new ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duo

open Queue (budget body data)
open Axle (Write Tracks State Command)
open CTS (Config Program)
open ForwardRhythm (Hit Read Active)
open ForwardLocal (now)
open ForwardBounce (Desk)
open Pulse (Word)
open ForwardTandem (item)
open ForwardSlice (device Device)

variable {p : Program} {O n d : Nat} {a b : Desk} {i j : Int} {w v : Word}
  {s r : State} {f : Config p} {e : Hit}

theorem write (a' : Active p O false n w a i) (g : fits (data p).length (body v))
    (u : 0<n) (l : v≠[]) (y : Write (data p).length v a i b j) :
    let d := (data p).length
    now d a≤now d b ∧ Path d (main i) (now d b-now d a) (main j) := by
  cases y with
  | idle => exact False.elim (l rfl)
  | put _ h k m =>
    obtain ⟨_,i',_⟩ := Axle.probe a'
    obtain ⟨rfl,rfl,rfl⟩ := h.unique i'
    rw [a'.clock] at h
    obtain ⟨p',q⟩ := probe h
    have r := cycle g l u k
    have o := m.moves.2.2
    rw [a'.clock]
    exact ⟨by omega,q.trans r (by omega)⟩

def Carried (d : Nat) (D : Device) (s t : State) (e : Hit) :=
  ∃ b, e.bit=some b ∧
    if item D s.slot b=[] then t.pair=e.out d ∧ t.clock=e.clock
    else b=true ∧ now d (e.out d)≤now d t.pair ∧
      Path d (main e.clock) (now d t.pair-now d (e.out d)) (main t.clock)

theorem carried (h : Tracks O s f) (r₀ : Read (data p).length s.pair s.clock e)
    (j : Command (data p).length (device p) s r) :
    Carried (data p).length (device p) s r e := by
  obtain ⟨_,b,k,i,m,_⟩ := j
  obtain rfl := r₀.unique k
  refine ⟨b,i,?_⟩
  split
  · rename_i g
    rw [g] at m
    exact m.unique .idle
  rename_i g
  obtain ⟨t,q,n,u,_,a'⟩ := h
  rw [t,u] at g m
  have b' : b=true := by
    cases b
    · rw [ForwardTandem.instruction] at g
      exact False.elim (g rfl)
    rfl
  refine ⟨b',?_⟩
  cases v : f.tape with
  | nil =>
    rw [v] at a'
    obtain ⟨_,r',l,_⟩ := a'.drain
    obtain rfl := r₀.unique r'
    rw [l,b'] at i
    contradiction
  | cons c w =>
    rw [v] at a'
    obtain ⟨_,r',_,_,_,z⟩ := a'.pop
    obtain rfl := r₀.unique r'
    exact write z (fits_item ..) (by omega) g m

end Rule30.Rotor.Front.Pair.Compass.Duo
