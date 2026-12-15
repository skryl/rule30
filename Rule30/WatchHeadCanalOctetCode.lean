import Rule30.WatchHeadCanalOctetWitness

/-! One finite interval per input length, with a common western
periodic ether. All references and times depend on length only. -/
namespace Rule30.SparseTag.Octet
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (seed)
open Tide (radius)
open Tide.Beat (encode)
set_option maxRecDepth 4500

def boundary (n : Nat) := ray n+Tide.Fixed.rightEdge (size n)
def span (n : Nat) := (boundary n-site 0).toNat
def inferN (L : Nat) := L/28-1
def code := Tide.Beat.stack (fun L => span (inferN L)) (fun L => physical (inferN L))

private theorem assemble (B : Int) (f : Bits → Row) (w : Bits) (x : Row) (e : f w=x)
    (l : Base x (site 0) 47) (r : ∀i≥B,x i=false) :
    (encode (B-site 0).toNat f).row w=x := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  rw [e]
  split
  · rename_i h
    rw [l _ h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [r _ (by omega)]
  simp [Period.read]


private theorem ageOrigin (q : Rotor.Front.Pair.Compass.Queue.Fast.Clock)
    (r : Int) (h : Focus.origin q r) (e : Nat) : Focus.origin (Focus.age q e) r :=
  ⟨h.1,fun i hi => Focus.blank q r h (q.P*e) i hi⟩

private theorem embedded (L : Nat → Nat) (f : Nat → Bits → Row) (w : Bits) :
    (Tide.Beat.stack L f).row w=(encode (L w.length) (f w.length)).row w := rfl

variable (n : Nat) (w : Bits)

theorem blank (i : Int) (h : boundary n≤i) : physical n w i=false := by
  let q := inlet n w
  have g : Focus.origin (reference n) radius := by
    have z : Focus.origin (seed program) radius := Focus.room _
    exact ageOrigin (seed program) radius z (phase n)
  have c : q.ref.tap (q.address+1)≤q.ref.d := by
    unfold Rotor.Front.Pair.Compass.Queue.Fast.Clock.tap;omega
  have e : radius-q.shift≤i := by
    change radius-((reference n).tap (address n+1)-ray n)≤i
    have r : address n+1<3*deadline (size n)+2 := by
      have := bySize n
      unfold address;omega
    have l := (seed program).decreasing r
    rw [reference,Focus.location]
    unfold boundary Tide.Fixed.rightEdge at h
    omega
  have f : Focus.origin q.ref radius := g
  have p := f.1
  change q.physical i=false
  rw [q.upper i (by unfold Cable.Duplex.Inlet.shift at e;omega)]
  exact Focus.blank _ radius f _ _ (by omega)

theorem installedCode (p : promised n w) : code.row w=physical n w := by
  rw [code,embedded]
  rw [show inferN w.length=n from recovery n (formed n p)]
  exact assemble (boundary n) (physical n) w _ rfl (synced n w).armed.1 (blank n w)

theorem initialized (p : promised n w) :
    (Tide.Beat.simulation Prefix.alarm).Rel (CTS.initial program w) (code.row w) := by
  rw [installedCode n w p,←actual n w]
  exact (trace n p).initial

end Rule30.SparseTag.Octet
