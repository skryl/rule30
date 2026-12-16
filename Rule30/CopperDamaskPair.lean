import Rule30.CopperDamaskDecode

/-! A prefix pass followed by a global broadcast, on one seed. A one-cell intervention keeps the decoded intermediate word fixed and applies the other selector to every write. -/
namespace Rule30.Copper.Damask
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Twill (delta Lens display restore early last running cell gate acc)
open DoubleRelay.Bobbin
set_option Elab.async false

variable {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)

theorem first {w : List α} (p : Track.kind c w=.prefix) :
    Track.step c w=Track.sweep c false w := by rw [Track.step,p]

theorem second {w : List α} (h : Track.kind c w=.broadcast) :
    Track.step c w=w.flatMap (c.output (w.any c.flag)) := by rw [Track.step,h]

theorem bothWords {w : List α} (p : Track.kind c w=.prefix) (e : Bool) :
    let y := trace a c w e
    let v := Track.step c w
    extract a c w.length y false=v ∧
    extract a c w.length y true=v.flatMap (c.output (v.any c.flag ^^ e)) := by
  dsimp only
  rw [outputs,outputs,first c p,state,branch]
  exact ⟨rfl,rfl⟩

theorem loaded {w : List α} (p : Track.kind c w=.prefix) :
    let k := kit a c
    let n := w.length
    let g := (Track.step c w).any c.flag
    let y := run (row k w)
    y (tick (lead n)) (place (width k n) (lead n)+4)=g ∧ informs k n y g := by
  dsimp only
  rw [first c p,←branch a c]
  exact ⟨carry _ _,alarm _ _⟩

theorem ordinary {w : List α} (p : Track.kind c w=.prefix)
    (b : Track.kind c (Track.step c w)=.broadcast) :
    let y := run (row (kit a c) w)
    let v := Track.step c w
    extract a c w.length y false=v ∧ extract a c w.length y true=Track.step c v := by
  have d := bothWords a c p false
  dsimp only at d ⊢
  rw [Bool.xor_false] at d
  rw [second c b]
  exact d

theorem positive {w : List α} (b : Track.kind c (Track.step c w)=.broadcast)
    (p : Track.kind c w=.prefix) : 0<(kit a c).n := by
  have z : Track.step c w≠[] := by intro t;rw [t] at b;contradiction
  rw [first c p] at z
  have y : ∃x q,c.output q x≠[] := by
    apply Classical.byContradiction
    intro h
    have g (x : α) (q : Bool) : c.output q x=[] :=
      Classical.byContradiction (fun t => h ⟨x,q,t⟩)
    have empty (v : List α) (q : Bool) : Track.sweep c q v=[] := by
      induction v generalizing q with
      | nil => rfl
      | cons x v ih => rw [Track.sweep,g,ih];rfl
    exact z (empty _ _)
  obtain ⟨x,q,e⟩ := y
  have l := a.bound x
  have t := Nat.lt_of_lt_of_le (List.length_pos_iff.mpr e) (fits a c q x)
  have j := Nat.mul_pos (show 0<a.n by omega) (show 0<room a c by unfold room;omega)
  change 0<a.n*room a c+a.n*room a c
  omega

theorem editedPair {w : List α} (p : Track.kind c w=.prefix)
    (b : Track.kind c (Track.step c w)=.broadcast) :
    let k := kit a c
    let n := w.length
    let y := Skein.altered (row k w) (tick (lead n)) (place (width k n) (lead n)+4)
    let v := Track.step c w
    extract a c n y false=v ∧
      extract a c n y true=v.flatMap (c.output (!(v.any c.flag))) ∧
      informs k n y (!(v.any c.flag)) := by
  have d := bothWords a c p true
  dsimp only at d
  rw [Bool.xor_true] at d
  have e := editedAlarm (kit a c) w (by intro t;rw [t] at p;contradiction) (positive a c b p)
  rw [branch,←first c p] at e
  unfold trace path running at d
  unfold path running at e
  rw [if_pos rfl,Twill.marked,size] at d e
  exact ⟨d.1,d.2,e⟩

end Rule30.Copper.Damask
