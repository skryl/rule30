import Rule30.TrackSpoolDuoStrikeOrbit

/-! The high-site test applies to either physical strip,
including the one behind the reset. -/
namespace Rule30.TrackSpool.Duo.Strike
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
open Quad (Q code)
open Cross (cross)
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {α : Type} (a : Alphabet α) (c : Controller α) (g : Bool)
  (v : List (Sym α))

def header :=
  if g then Quad.lead false ++ (record a c false v ++ separator) else Quad.lead false

def window := header a c g v ++ (record a c g v ++ Quad.terminal)

def rest :=
  if g then [] else Quad.bits "001001001100" ++ (record a c true v ++ Quad.terminal)

theorem shape : words a c v=window a c g v ++ rest a c g v := by
  cases g <;> simp [words,pair,window,header,rest,separator,List.append_assoc]

theorem entrance : (cross Quad.east (header a c g v)).1=code zero := by
  cases g
  · exact (Quad.start false).2
  rw [header,if_pos rfl,Cross.join]
  dsimp only
  rw [(Quad.start false).2]
  exact Quad.combine (carryOut a (radius a c) (action a c false) zero v) (reset _)

theorem anchor (z : Int) : atStrip a c z v.length g=z-↑(header a c g v).length := by
  cases g
  · rfl
  rw [atStrip,if_pos rfl,header,if_pos rfl,List.length_append,List.length_append,record,total,
    (Quad.start _).1,show separator.length=53 from rfl,secondAt,finish]
  omega

variable {a c v} {x : Row} {z : Int}

theorem available (d : Installed a c x z v) :
    Cross.view x 0 z (window a c g v).length=window a c g v := by
  have f := d.layout
  rw [shape a c g,List.length_append,Cross.collect] at f
  exact (List.append_inj f (Cross.length _ _ _ _)).1

theorem fit (a : Alphabet α) (c : Controller α) (v : List (Sym α)) :
    (window a c g v).length≤extent a c v.length+1 := by
  have d := measure a c v
  rw [shape a c g,List.length_append] at d
  omega

def altered (a : Alphabet α) (c : Controller α) (g : Bool) (x : Row)
    (z : Int) (v : List (Sym α)) (i : Nat) :=
  edited x z (extent a c v.length+1) ((header a c g v).length+i)

theorem flip (d : Installed a c x z v) (u : Bool) {i : Nat}
    (k : Quad.Cut.Changed true zero (record a c g v) i (scan (action a c g) zero v))
    (l : i<(record a c g v).length) :
    cursor (altered a c g x z v i) (base a c v.length 2) z a c v.length g u=
      (cursor (run x (base a c v.length 2)) (base a c v.length 2) z a c v.length g u ^^ u) := by
  have h := probe u d.front (available g d) (fit g a c v) (entrance a c g v)
    (carryOut a (radius a c) (action a c g) zero v) k l
  rw [record,total] at h
  rw [returned (d.active 2),cursor,altered,finish,anchor a c g v]
  exact h

end Rule30.TrackSpool.Duo.Strike
