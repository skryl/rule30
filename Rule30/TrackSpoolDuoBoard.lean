import Rule30.TrackSpoolDuoBounds

/-! Install both hypotheses in one finite patch of a common
period-five background. A fixed separator resets the scan
between them after recording the first pair of terminal bits. -/
namespace Rule30.TrackSpool.Duo
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
open Quad (Q Live)
open Cross (cross)
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

variable {α : Type} (a : Alphabet α) (c : Controller α)

def record (g : Bool) (v : List (Sym α)) := strip a (radius a c) (action a c g) v
def pair (v : List (Sym α)) :=
  record a c false v ++ (separator ++ (record a c true v ++ Quad.terminal))
def words (v : List (Sym α)) := Quad.lead false ++ pair a c v
def board (z : Int) (v : List (Sym α)) : Row := fun i =>
  if i≤z then (words a c v)[(z-i).toNat]?.getD (Pulse.base z i)
  else Pulse.base z i
def length (n : Nat) := width a (radius a c)*n
def extent (n : Nat) := 8+(length a c n+(53+(length a c n+41)))
def atStrip (z : Int) (n : Nat) (g : Bool) :=
  if g then secondAt a (radius a c) (z-8) n else z-8
def ReadyAt (x : Row) (s : Nat) (z : Int) (v : List (Sym α)) :=
  Live x s (z-8) zero (pair a c v)

theorem measure (v : List (Sym α)) : (words a c v).length=extent a c v.length := by
  simp only [words,pair,record,List.length_append,total,(Quad.start _).1]
  rfl

theorem east (z : Int) (v : List (Sym α)) : Front.East (board a c z v) z := by
  intro i l
  rw [board,if_neg (by omega)]

theorem west (z : Int) (v : List (Sym α)) {i : Int} (l : i≤z-↑(extent a c v.length)) :
    board a c z v i=Pulse.base z i := by
  rw [board,if_pos (by omega),List.getElem?_eq_none (by rw [measure];omega)];rfl

theorem fits (z : Int) (v : List (Sym α)) :
    Cross.view (board a c z v) 0 z (words a c v).length=words a c v := by
  apply Cross.see
  intro j l
  rw [Cross.raw,run,Int.natCast_zero,Int.add_zero,board,if_pos (by omega),
    show (z-(z-↑j)).toNat=j by omega,List.getElem?_eq_getElem l];rfl

theorem ready (z : Int) (v : List (Sym α)) {e : Nat} (l : extent a c v.length≤e) :
    ReadyAt a c (board a c z v) (Quad.date e) z v := by
  let x := board a c z v
  have u : Front.East x z := east _ _ _ _
  have hh : Cross.border x (Quad.date e) z 6=Quad.east :=
    congrArg (List.take 6) (Cross.lead x z u e)
  have g : Cross.view x (Quad.date e+6) z (words a c v).length=words a c v := by
    rw [Quad.date,show Cross.time e+6+6=Cross.time e+12 by omega,
      Cross.recalled u (by rwa [measure])]
    exact fits _ _ _ _
  rw [words,List.length_append,Cross.collect] at g
  obtain ⟨f,b⟩ := List.append_inj g (Cross.length _ _ _ _)
  have d := Cross.block x (Quad.date e) z 6 (Quad.lead false).length
  rw [hh,f] at d
  have h := (congrArg Prod.fst d).symm.trans (Quad.start false).2
  rw [(Quad.start _).1] at b h
  exact ⟨h,b⟩

variable {a c} {v : List (Sym α)} {x : Row} {z : Int} {s : Nat}

theorem frontHalf {a b : Word} (g : Live x s z zero (a ++ (separator ++ b))) :
    Live x s z zero (a ++ Quad.terminal) := by
  rw [separator,List.append_assoc,←List.append_assoc] at g
  exact Quad.head g

theorem backHalf {a b : Word} {q : Q} (g : Live x s z zero (a ++ (separator ++ b)))
    (h : (cross (Quad.code zero) a).1=Quad.code q) :
    Live x s (z-↑a.length-53) zero b := by
  have d := Quad.jump (Quad.jump g h) (reset q)
  rw [show separator.length=53 from rfl] at d
  exact d

theorem branch (g : ReadyAt a c x s z v) (b : Bool) :
    Live x s (atStrip a c z v.length b) zero (record a c b v ++ Quad.terminal) := by
  cases b
  · exact frontHalf (b:=record a c true v++Quad.terminal) g
  have h := backHalf (a:=record a c false v) (b:=record a c true v++Quad.terminal) g
    (carryOut a (radius a c) (action a c false) zero v)
  rw [record,total] at h
  exact h

theorem prepared (g : ReadyAt a c x s z v) (b : Bool) :
    Live x s (atStrip a c z v.length b) zero (strip a (radius a c) (action a c b) v) :=
  Quad.head (branch g b)

def cursor (y : Row) (s : Nat) (z : Int) (a : Alphabet α) (c : Controller α) (n : Nat)
    (b u : Bool) :=
  y (finish a (radius a c) (atStrip a c z n b) n-↑(if u then 12 else 40 : Nat)+↑s)

theorem returned (g : ReadyAt a c x s z v) (b u : Bool) :
    cursor (run x s) s z a c v.length b u=Quad.cursor (scan (action a c b) zero v) u := by
  have h := Quad.jump (v:=Quad.terminal) (branch g b)
    (carryOut a (radius a c) (action a c b) zero v)
  rw [record,total] at h
  obtain ⟨p,d⟩ := Quad.done (scan (action a c b) zero v)
  cases u
  · exact Option.some.inj ((Quad.peek h (i:=40) (by decide +kernel)).symm.trans p)
  exact Option.some.inj ((Quad.peek h (i:=12) (by decide +kernel)).symm.trans d)

end Rule30.TrackSpool.Duo
