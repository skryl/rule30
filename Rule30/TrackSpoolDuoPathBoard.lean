import Rule30.TrackSpoolDuoPathSeam

/-! Two physical strips, one for each possible first branch. The
second branch is read before the separator. The fixed mask budget
depends on the controller table and the starting label only. -/
namespace Rule30.TrackSpool.Duo.Twins.Path
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open HiddenTile.Ivy.Fifo (Word)
open Quad (Q Live)
set_option Elab.async false
set_option maxHeartbeats 420000
set_option maxRecDepth 4000

variable {n : Nat} (p : Program (Fin n)) (q : Fin n) (g b : Bool)

def peak (g : Bool) :=
  let a := Twin.symbols n
  max (span a (mask₁ p q g))
    (max (span a (mask₂ p q g false)) (span a (mask₂ p q g true)))
def radius := max (span (Twin.symbols n) (mask₀ p))
  (max (peak p q false) (peak p q true))+1

theorem fit {f : Table (Cell n)} (e : span (Twin.symbols n) f<radius p q) :
    Fits f (radius p q) := by
  intro v t
  have j := enough (fun v => bound (fun s => (f v s).length) (Twin.symbols n).symbols)
    (available v)
  have k := enough (fun s => (f v s).length) ((Twin.symbols n).mem_symbols t)
  exact Nat.lt_of_le_of_lt (Nat.le_trans k j) e

theorem fits₀ : Fits (mask₀ p) (radius p q) := by
  apply fit
  unfold radius
  omega

theorem fits₁ : Fits (mask₁ p q g) (radius p q) := by
  apply fit
  simp only [radius,peak]
  cases g <;> omega

theorem fits₂ : Fits (mask₂ p q g b) (radius p q) := by
  apply fit
  simp only [radius,peak]
  cases g <;> cases b <;> omega

def record := strip (Twin.symbols n) (radius p q) (gateAt p q g)
def content (v : Tape n) := record p q false v ++ (separator ++ record p q true v)
def patch (v : Tape n) := Quad.lead false ++ content p q v
def extent (m : Nat) :=
  let l := width (Twin.symbols n) (radius p q)*m
  8+(l+(53+l))
def atStrip (z : Int) (m : Nat) :=
  if g then secondAt (Twin.symbols n) (radius p q) (z-8) m else z-8

def board (z : Int) (v : Tape n) (i : Int) :=
  if i≤z then (patch p q v)[(z-i).toNat]?.getD (Pulse.base z i)
  else Pulse.base z i

def Ready (x : Row) (z : Int) (v : Tape n) :=
  ∀i,z-↑(extent p q v.length)<i → x i=board p q z v i

def date (m i : Nat) := Quad.date (extent p q m+i)

theorem measure (v : Tape n) : (patch p q v).length=extent p q v.length := by
  simp only [patch,content,record,List.length_append,total,(Quad.start _).1]
  rfl

theorem standalone (z : Int) (v : Tape n) : Ready p q (board p q z v) z v :=
  fun _ _ => rfl

variable {p q} {v : Tape n} {x : Row} {z : Int}

theorem Ready.east (d : Ready p q x z v) : Front.East x z := by
  intro i l
  rw [d i (by omega),board,if_neg (by omega)]

theorem Ready.layout (d : Ready p q x z v) :
    Cross.view x 0 z (patch p q v).length=patch p q v := by
  apply Cross.see
  intro j l
  have k := l
  rw [measure] at k
  rw [Cross.raw,run,Int.natCast_zero,Int.add_zero,d _ (by omega),board,if_pos (by omega),
    show (z-(z-↑j)).toNat=j by omega,List.getElem?_eq_getElem l];rfl

theorem Ready.window (d : Ready p q x z v) (i : Nat) :
    Live x (date p q v.length i) (z-8) zero (content p q v) := by
  let e := extent p q v.length+i
  have hh : Cross.border x (Quad.date e) z 6=Quad.east :=
    congrArg (List.take 6) (Cross.lead x z d.east e)
  have j : Cross.view x (Quad.date e+6) z (patch p q v).length=patch p q v := by
    rw [Quad.date,show Cross.time e+6+6=Cross.time e+12 by omega,
      Cross.recalled d.east (by rw [measure];unfold e;omega)]
    exact d.layout
  rw [patch,List.length_append,Cross.collect] at j
  obtain ⟨f,w⟩ := List.append_inj j (Cross.length _ _ _ _)
  have k := Cross.block x (Quad.date e) z 6 (Quad.lead false).length
  rw [hh,f] at k
  have h := (congrArg Prod.fst k).symm.trans (Quad.start false).2
  rw [(Quad.start _).1] at w h
  exact ⟨h,w⟩

theorem Ready.live (d : Ready p q x z v) (i : Nat) (g : Bool) :
    Live x (date p q v.length i) (atStrip p q g z v.length) zero (record p q g v) := by
  cases g
  · exact Quad.head (v:=separator++record p q true v) (d.window i)
  have h := backHalf (a:=record p q false v) (b:=record p q true v) (d.window i)
    (carryOut (Twin.symbols n) (radius p q) (gateAt p q false) zero v)
  rw [record,total] at h
  exact h

end Rule30.TrackSpool.Duo.Twins.Path
