import Rule30.TrackSpoolDuoPathControl

/-! An ordinary physical board displays the complete unmarked
binary tape at the next two *instruction* boundaries. Each
observation uses the same pair of adjacent return dates for
all inputs of a given geometry. -/
namespace Rule30.TrackSpool.Duo.Twins.Path
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open Quad (Q)
set_option Elab.async false
set_option maxHeartbeats 500000

variable {n : Nat} (p : Program (Fin n)) (q : Fin n)

def screen (z : Int) (m k i j : Nat) (y y' : Row) :=
  let c := controls p q z m k j y y'
  let f := if i=0 then mask₀ p else
    if i=1 then mask₁ p q c.lo else mask₂ p q c.lo c.hi
  display (Twin.symbols n) (radius p q) y j (atStrip p q c.lo z m) f m

def observe (x : Row) (z : Int) (m k i : Nat) :=
  let t := date p q m i
  screen p q z m k i t (run x t) (run x (t+1))

theorem ordered (m i : Nat) : date p q m i+1<date p q m (i+1) := by
  have := Nat.two_pow_pos (extent p q m+i)
  unfold date Quad.date Cross.time
  rw [←Nat.add_assoc,Nat.pow_succ]
  omega

variable {p q} {x : Row} {z : Int} {u v : Twin.Bank} {s : Two.Config (Fin n)}

theorem start (d : Ready p q x z (symbols q u v)) :
    observe p q x z (symbols q u v).length u.length 0=word p (layout q u v) := by
  let m := (symbols q u v).length
  let j := date p q m 0
  let g := (controls p q z m u.length j (run x j) (run x (j+1))).lo
  have e := complete (d.live 0 g) (fits₀ p q)
  simp only [observe,screen,↓reduceIte]
  exact e.trans (original p q g _ _)

variable (d : Ready p s.pc x z (symbols s.pc u v)) (a : Twin.Fit s u)
  (l : ¬Two.stopped p s) (h : ¬Two.stopped p (Two.step p s))
include d a l h

theorem first :
    observe p s.pc x z (symbols s.pc u v).length u.length 1=
      word p (operation p s.pc (tested p s) (layout s.pc u v)) := by
  let g := tested p s
  have e := complete (d.live 1 g) (fits₁ p s.pc g)
  simp only [observe,screen,decoded d a l h,Pair.pairValue,show ¬(1:Nat)=0 by decide,↓reduceIte]
  exact e.trans (expanded p s.pc g _ _)

theorem second :
    observe p s.pc x z (symbols s.pc u v).length u.length 2=
      word p (operation p (Two.step p s).pc (tested p (Two.step p s))
        (operation p s.pc (tested p s) (layout s.pc u v))) := by
  let g := tested p s
  let b := tested p (Two.step p s)
  have e := complete (d.live 2 g) (fits₂ p s.pc g b)
  have k := e.trans (repeated p s.pc g b _ _)
  rw [show Pair.dest p s.pc g=(Two.step p s).pc from Pair.chosen p s] at k
  simp only [observe,screen,decoded d a l h,Pair.pairValue,show ¬(2:Nat)=0 by decide,
    show ¬(2:Nat)=1 by decide,↓reduceIte]
  exact k

end Rule30.TrackSpool.Duo.Twins.Path
