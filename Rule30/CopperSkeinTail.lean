import Rule30.CopperSkeinSwap

/-! The receiver stays operational through the whole remaining program, including after the edit. All data and clock updates in the resumed trajectory are ordinary Rule 30. -/
namespace Rule30.Copper.Skein
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → switchBit
set_option Elab.async false

open ForwardLoom.Toggle (join)
open Rotor.Front.Pair.Compass.Queue.Flare.Back (past)
open Weft (onset detects)

variable {x : Row} {b : State} {u l : Nat}

theorem intact (v : u≤l) (q : Packet (run x (78*u)) (coast l) b)
    (s : Nat) (hs : s<78*u+26*coast l) :
    ForwardLoom.Toggle.Clear (run x s) (78*u+26*coast l-s) := by
  intro i hi
  by_cases e : s<78*u
  · have p := q.1
    rw [show 78*u=s+(78*u-s) by omega,run_add] at p
    rw [past p i (by unfold atSite site coast;omega),ForwardLoom.Toggle.plain]
    exact same (by unfold coast atSite site;omega)
  rw [show coast l=2*(103*l) by unfold coast;omega] at q
  have y := q.walk.2 (s-78*u) (by unfold coast at hs;omega)
  rw [←run_add,show 78*u+(s-78*u)=s by omega,
    show 52*(103*l)-(s-78*u)=78*u+26*coast l-s by unfold coast;omega] at y
  exact y i hi

theorem walked (q : Packet (run x (78*u)) (coast l) b) :
    Packet (run x (78*u+26*coast l)) 0 b := by
  rw [show coast l=2*(103*l) by unfold coast;omega] at q
  rw [run_add,show 26*coast l=52*(103*l) by unfold coast;omega]
  exact q.walk.1

theorem behavior (v : u≤l) (q : Packet (run x (78*u)) (coast l) b) :
    let d := 78*u+26*coast l
    (b=.first → onset (join x d) (d+15)) ∧
    (b≠.first → ¬detects (join x d)) :=
  Weft.answer (intact v q) (walked q)

def tip (l k : Nat) := atSite (coast l+3*k)+4

theorem tail (u v : Tape) (a : Bool)
    (h : u.foldl act .first=pin a) :
    let n := (u++Op.swap::v).length
    let k := (Op.swap::v).length
    let z := row (u++Op.swap::v) .first
    let y := switchBit (run z (78*u.length)) (tip n k)
    let b := (Op.swap::v).foldl act (pin (!a))
    (b=.first → onset y (duration n-78*u.length+15)) ∧
    (b≠.first → ¬detects y) := by
  obtain ⟨y,p,g⟩ := rewrite u (w:=Op.swap::v) (a:=true) (packet _ _)
  change Packet _ _ (u.foldl act .first) at p
  rw [h] at p
  have z := behavior (by simp only [List.length_append,List.length_cons];omega) (carry p)
  dsimp only at z ⊢
  rw [show pin true=.first from rfl] at g
  rw [row,g]
  have r (n d : Nat) (w : Tape) (y : Row) :
      switchBit (join (load (coast n) w y) d) (tip n w.length)=
        join (load (coast n) w (change y (front (coast n) w))) d :=
    unfoldBit _ _ _ _
  rw [r,show duration (u++Op.swap::v).length-78*u.length=
      78*(v.length+1)+26*coast (u++Op.swap::v).length by
      unfold duration;rw [List.length_append,List.length_cons];omega]
  exact z

end Rule30.Copper.Skein
