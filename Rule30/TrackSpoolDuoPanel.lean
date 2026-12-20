import Rule30.TrackSpoolDuoWire

/-! At T−6 the carry and the initial symbol select a single
bank. The bit index names a distinct copy of its neutral tile.
A low mask position is sampled from a physical low site. -/
namespace Rule30.TrackSpool.Duo
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
open Quad (Q Live code token tile)
set_option Elab.async false
set_option maxHeartbeats 1200000

def locate (z : Int) (r j : Nat) := z-↑(304*r*j)
def point (z : Int) (r j : Nat) (q : Q) (i : Nat) :=
  Quad.pairAt (Quad.unitAt (locate z r j) i) (Quad.shift q true)
def tap (y : Row) (s : Nat) (z : Int) (r j : Nat) (q : Q) (i : Nat) (b : Bool) :=
  y (point z r j q i-↑(if b then 35 else 18 : Nat)+↑s)
def packet (y : Row) (s : Nat) (z : Int) (r j : Nat) (q : Q) (w : Word) :=
  let f := tap y s z r j q
  if f 0 true then List.ofFn (fun i : Fin w.length => f (i.val+1) w[i]) else []

variable {α : Type} {a : Alphabet α} {u : Sym α → Action} {t : Sym α}
  {x : Row} {z : Int} {s r n i j k : Nat} {q d : Q}
  {w : Word} {js : List Nat} {v : List (Sym α)}

theorem index (g : Live x s z q (field r n js ++ w)) (l : js[j]?=some k) (h : i<r) :
    Live x s (Quad.unitAt (locate z r j) i) q (tile (decide (n=k))) := by
  induction js generalizing z j with
  | nil => contradiction
  | cons e js ih =>
    rw [field,List.flatMap_cons,←field,List.append_assoc] at g
    cases j
    · have y : e=k := by simpa using l
      subst e
      rw [locate,Nat.mul_zero,Int.natCast_zero,Int.sub_zero]
      exact Quad.panel (w:=field r n js++w) g h
    rename_i j
    have d := Quad.jump g (hold q r _)
    rw [segmentWidth] at d
    rw [show locate z r (j+1)=locate (z-↑(304*r:Nat)) r j by
      unfold locate;rw [Nat.mul_succ];omega]
    exact ih d l

theorem seen (g : Live x s z q (unit a r u t)) (l : j<a.B/2) (h : i<r) (b : Bool) :
    tap (run x s) s z r j d i b=(b && decide (q=d ∧ a.place t=j)) := by
  have f : (List.range (a.B/2))[j]?=some j := by simp [l]
  have c := index (w:=gate (u t)) (n:=a.place t) g f h
  have y := Quad.blocks (n:=4) (b:=decide (a.place t=j)) c (i:=Quad.shift d true)
    (Nat.mod_lt _ (by decide))
  have r₀ := Quad.head (u:=token (decide (a.place t=j)))
    (v:=token (!decide (a.place t=j))) y
  have e := Quad.switch (Quad.turn q (Quad.shift d true)) (decide (a.place t=j))
  cases b
  · exact Option.some.inj ((Quad.peek r₀ (i:=18) (by rw [Quad.tokenWidth];decide)).symm.trans
      e.2.2.2)
  have t₀ := Option.some.inj ((Quad.peek r₀ (i:=35) (by rw [Quad.tokenWidth];decide)).symm.trans
    e.2.1)
  have v₀ := Quad.rotateTo q d (decide (a.place t=j)) true
  simp only [↓reduceIte,decide_eq_true_eq] at v₀ t₀
  rw [v₀] at t₀
  exact t₀

theorem material (g : Live x s z q (unit a r u t)) (l : j<a.B/2) (h : w.length<r)
    (d : Q) :
    packet (run x s) s z r j d w=if q=d ∧ a.place t=j then w else [] := by
  rw [packet,seen g l (show 0<r by omega)]
  simp only [Bool.true_and,decide_eq_true_eq]
  split
  · rename_i e
    apply List.ext_getElem (by simp)
    intro i u h₀
    rw [List.getElem_ofFn,seen g l (by simp;omega),decide_eq_true e,Bool.and_true];rfl
  rfl

theorem passed (g : Live x s z q (strip a r u (t::v))) :
    Live x s (next a r z) (advance (u t) q) (strip a r u v) := by
  have h := Quad.jump (v:=strip a r u v) g (act a r u q t)
  rw [unitWidth] at h
  exact h

theorem first (g : Live x s z q (strip a r u (t::v))) :
    Live x s z q (unit a r u t) :=
  Quad.head (v:=strip a r u v) g

end Rule30.TrackSpool.Duo
