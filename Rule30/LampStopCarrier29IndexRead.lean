import Rule30.LampStopCarrier29IndexBoard

/-! Reuse one computed index at each of arbitrarily many tables on one orbit. -/
namespace Rule30.LampStop.Carrier29.Index
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

variable {v : List Bool} {j : Nat}

def origin (w u : List Bool) := start w+718*u.length
def cut (w u : List Bool) := entry w+1008*u.length
def station (w u : List Bool) := coordinate (origin w u) (cut w u)
def date (w u : List Bool) (j : Nat) := origin w u+1008*j+43

theorem enter (w u v : List Bool) :
    Arrival (board w (u++v)) (cut w u) (phase w+7*u.length) (origin w u+290*w.count true) ∧
    Fields (board w (u++v)) (cut w u) (phase w+7*u.length) v := by
  obtain ⟨a,s⟩ := initial w (u++v)
  have g := through u a (by unfold entry;omega) s
  rw [show start w+290*w.count true+718*u.length=origin w u+290*w.count true by
    unfold origin;omega] at g
  exact g

theorem listen (w u : List Bool) (l : j<v.length) (r : j≤w.count true) :
    portRead (board w (u++v)) (station w u) (date w u j)=pair (decide (j=w.count true)) v[j] := by
  obtain ⟨a,s⟩ := enter w u v
  have d : v=v.take j++v[j]::v.drop (j+1) := by
    rw [←List.drop_eq_getElem_cons l,List.take_append_drop]
  conv at s => arg 4;rw [d]
  have e : (v.take j).length=j := by simp [Nat.min_eq_left (Nat.le_of_lt l)]
  have g := pair_at (v.take j) a (by unfold cut entry;omega) s (by omega)
  rw [e] at g
  exact g

theorem select (w u : List Bool) (l : w.count true<v.length) :
    let x := board w (u++v)
    let c := station w u
    let k := w.count true
    let b := v[k]
    (∀j<k,portRead x c (date w u j)=(false,false)) ∧
      portRead x c (date w u k)=(b,!b) := by
  constructor
  · intro j f
    rw [listen w u (by omega : j<v.length) (by omega),decide_eq_false (by omega)]
    rfl
  dsimp only
  rw [listen w u l (Nat.le_refl _),decide_eq_true rfl]
  rfl

theorem missed (w u : List Bool) (l : v.length≤w.count true) (j : Nat) (d : j<v.length) :
    portRead (board w (u++v)) (station w u) (date w u j)=(false,false) := by
  rw [listen w u d (by omega),decide_eq_false (by omega)]
  rfl

theorem reused (w u v z : List Bool) (l : w.count true<v.length) :
    let x := board w (u++v++z)
    let c := station w u
    let k := w.count true
    let b := v[k]
    (∀j<k,portRead x c (date w u j)=(false,false)) ∧
      portRead x c (date w u k)=(b,!b) ∧
      Arrival x (cut w (u++v)) (phase w+7*(u++v).length)
        (origin w (u++v)+290*k) := by
  have r := (enter w (u++v) z).1
  have g := select (v:=v++z) w u (by simp;omega)
  dsimp only at g ⊢
  rw [List.getElem_append_left l,←List.append_assoc] at g
  exact ⟨g.1,g.2,r⟩

theorem spacing (w u v : List Bool) :
    station w (u++v)=station w u-290*↑v.length := by
  unfold station coordinate origin cut
  rw [List.length_append]
  omega

end Rule30.LampStop.Carrier29.Index
