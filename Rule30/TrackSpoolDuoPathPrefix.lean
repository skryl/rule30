import Rule30.TrackSpoolDuoPathDecision

/-! A second, later, physical view of the first instruction's raw
binary output. Its first bank is a genuine prefix of that tape.
This version uses the intervenable fifth-layer taps. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Hit
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open HiddenTile.Ivy.Fifo (Word)
open Quad (Q)
open scoped List
set_option Elab.async false
set_option maxHeartbeats 70000

variable {n : Nat} (p : Program (Fin n)) (q : Fin n) (g : Bool)

def mask (b : Bool) := mask₁ p q g ⟨b,false⟩

def prefixWord (v : Tape n) := output (gateAt p q g) (mask₁ p q g) zero v

def showAt (z : Int) (m k : Nat) (y : Row) :=
  Middle.display (Twin.symbols n) (radius p q) y (date p q m 1)
    (atStrip p q g z m) (mask p q g) k

def image (x : Row) (z : Int) (m r k : Nat) :=
  let t := date p q m 1
  let low := run x (t+1) (seam p q false z m r-6+↑(t+1:Nat))
  showAt p q low z m k (run x (t+1))

def tail (u : Twin.Bank) : Tape n :=
  .cell false (.seam q)::(u.map (fun b => .shadow (.token q b)) ++ [.last])

def left (u : Twin.Bank) := Track.mark true (u.map (Twin.Cell.token q))

theorem split (u w : Twin.Bank) : symbols q u w=left q u++tail q w := rfl

theorem sizeLeft (u : Twin.Bank) : (left q u).length=u.length := by
  cases u <;> simp [left,Track.mark]

theorem prefixImage (l v : Tape n) : prefixWord p q g l <+: prefixWord p q g (l++v) := by
  have k (d : Q) (w : Tape n) : output (gateAt p q g) (mask₁ p q g) d (w++v)=
      output (gateAt p q g) (mask₁ p q g) d w ++
      output (gateAt p q g) (mask₁ p q g) (scan (gateAt p q g) d w) v := by
    induction w generalizing d with
    | nil => rfl
    | cons t w ih => rw [List.cons_append,output,output,ih,List.append_assoc,scan]
  exact ⟨_,(k zero l).symm⟩

variable {p q} {x : Row} {z : Int} {l v : Tape n} {u w : Twin.Bank}
    {s : Two.Config (Fin n)}

theorem exposed (d : Ready p q x z (l++v)) :
    let m := (l++v).length
    showAt p q g z m l.length (run x (date p q m 1+1))=prefixWord p q g l := by
  have h := d.live 1 g
  rw [record,strip,List.flatMap_append] at h
  have f : Middle.Fits (mask p q g) (radius p q) :=
    fun b t => fits₁ p q g ⟨b,false⟩ t
  exact Middle.complete (v:=l) (Quad.head (v:=strip _ _ _ v) h) f

theorem seen (d : Ready p s.pc x z (symbols s.pc u w)) (a : Twin.Fit s u)
    (l : ¬Two.stopped p s) (h : ¬Two.stopped p (Two.step p s)) :
    let m := (symbols s.pc u w).length
    let f := image p s.pc x z m u.length
    let t := observe p s.pc x z m u.length 1
    f m=t ∧ f u.length=prefixWord p s.pc (tested p s) (left s.pc u) ∧ f u.length <+: t := by
  have e := congrArg Q.lo (decoded d a l h 1)
  simp only [controls,Pair.pairValue] at e
  have d' := d
  rw [split] at d'
  have y := exposed (tested p s) d'
  rw [←split,sizeLeft] at y
  have f : Middle.Fits (mask p s.pc (tested p s)) (radius p s.pc) :=
    fun b t => fits₁ p s.pc (tested p s) ⟨b,false⟩ t
  have k := Middle.complete (d.live 1 (tested p s)) f
  have j := complete (d.live 1 (tested p s)) (fits₁ p s.pc (tested p s))
  have t : observe p s.pc x z (symbols s.pc u w).length u.length 1=
      prefixWord p s.pc (tested p s) (symbols s.pc u w) := by
    simp only [observe,screen,decoded d a l h,Pair.pairValue,show ¬(1:Nat)=0 by decide,↓reduceIte]
    exact j
  simp only [image,e,t]
  have r := prefixImage p s.pc (tested p s) (left s.pc u) (tail s.pc w)
  rw [←split] at r
  exact ⟨k,y,by rw [y];exact r⟩

end Rule30.TrackSpool.Duo.Twins.Path.Hit
