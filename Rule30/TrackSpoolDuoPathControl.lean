import Rule30.TrackSpoolDuoPathBoard

/-! Two adjacent dates at each return. Offset six at the later
date gives the first decision. Offset twelve of the selected
strip at the earlier date gives the next decision. Both are
literal cells at the separator slot, independent of its symbol
mask. -/
namespace Rule30.TrackSpool.Duo.Twins.Path
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open Quad (Q Live)
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

variable {n : Nat} {p : Program (Fin n)} {q : Fin n}
  {x : Row} {z : Int} {j r : Nat} {a : Q} {b : Bool}

theorem pins (h : Live x j z a (Quad.token b)) :
    Cross.raw x (j+1) (z-6)=a.lo ∧ Cross.raw x j (z-12)=a.hi := by
  have k : (Cross.cross (Quad.code a) (Quad.token b)).2[12]?=some a.hi := by
    rcases a with ⟨d,e⟩
    cases d <;> cases e <;> cases b <;> decide +kernel
  exact ⟨Option.some.inj ((Quad.History.stage h (i:=6) (by rw [Quad.tokenWidth];decide)).symm.trans
    (Quad.History.pin a b).1),
    Option.some.inj ((Quad.peek h (i:=12) (by rw [Quad.tokenWidth];decide)).symm.trans k)⟩

theorem panel {α : Type} {A : Alphabet α} {u : Sym α → Action} {t : Sym α}
    (h : Live x j z a (unit A r u t)) (l : 0<r) :
    Cross.raw x (j+1) (z-6)=a.lo ∧ Cross.raw x j (z-12)=a.hi := by
  have f : 0<A.B/2 := by have := A.base;omega
  have k : (List.range (A.B/2))[0]?=some 0 := by simp [f]
  have e := index (w:=gate (u t)) (n:=A.place t) h k l
  rw [Quad.unitAt,locate,Nat.mul_zero,Nat.mul_zero,Int.natCast_zero,Int.sub_zero,Int.sub_zero] at e
  have y := Quad.blocks (n:=4) (b:=decide (A.place t=0)) e (i:=0) (by decide)
  rw [Quad.pairAt,Nat.mul_zero,Int.natCast_zero,Int.sub_zero] at y
  exact pins (Quad.head (v:=Quad.token (!decide (A.place t=0))) y)

def seam (p : Program (Fin n)) (q : Fin n) (g : Bool) (z : Int) (m k : Nat) :=
  Duo.finish (Twin.symbols n) (radius p q) (atStrip p q g z m) k

def controls (p : Program (Fin n)) (q : Fin n) (z : Int) (m k j : Nat)
    (y y' : Row) : Q :=
  let g := y' (seam p q false z m k-6+↑(j+1:Nat))
  ⟨g,y (seam p q g z m k-12+↑j)⟩

def cell (x : Row) (j : Nat) (z : Int) : Q :=
  ⟨Cross.raw x (j+1) (z-6),Cross.raw x j (z-12)⟩

variable {u v : Twin.Bank}

theorem sensor (d : Ready p q x z (symbols q u v)) (i : Nat) (g : Bool) :
    let m := (symbols q u v).length
    cell x (date p q m i) (seam p q g z m u.length)=
      scan (gateAt p q g) zero (Track.mark true (u.map (Twin.Cell.token q))) := by
  have h := d.live i g
  let left := Track.mark true (u.map (Twin.Cell.token q))
  let right := v.map (fun a => Sym.shadow (Twin.Cell.token q a)) ++ [.last]
  have f : left.length=u.length := by cases u <;> simp [left,Track.mark]
  have k := Strike.atSlot (Twin.symbols n) (radius p q) (gateAt p q g)
    zero left (.cell false (.seam q)) right h
  rw [f] at k
  have t := panel k (by unfold radius;omega)
  dsimp only [cell,seam]
  rw [t.1,t.2]

theorem independent (p : Program (Fin n)) (q : Fin n) (g b : Bool) (u : Tape n)
    (a d : Q) (l : a.lo=d.lo) :
    (scan (gateAt p q g) a u).lo=(scan (gateAt p q b) d u).lo := by
  induction u generalizing a d with
  | nil => exact l
  | cons t u ih =>
    rw [scan,scan]
    apply ih
    rw [advanceAt,advanceAt]
    simp [l]

theorem decoded {s : Two.Config (Fin n)} (d : Ready p s.pc x z (symbols s.pc u v))
    (a : Twin.Fit s u) (l : ¬Two.stopped p s) (h : ¬Two.stopped p (Two.step p s)) (i : Nat) :
    let m := (symbols s.pc u v).length
    let j := date p s.pc m i
    controls p s.pc z m u.length j (run x j) (run x (j+1))=Pair.pairValue p s := by
  let w := Track.mark true (u.map (Twin.Cell.token s.pc))
  have c := entry p s a l h
  have k := congrArg Quad.Q.lo (sensor d i false)
  have e := congrArg Quad.Q.hi ((sensor d i (tested p s)).trans c)
  have b := k.trans ((independent p s.pc false (tested p s) w zero zero rfl).trans
    (congrArg Quad.Q.lo c))
  simp only [cell,Cross.raw,Pair.pairValue] at b e
  simp only [controls,b,e,Pair.pairValue]

end Rule30.TrackSpool.Duo.Twins.Path
