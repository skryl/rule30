import Rule30.BobbinTritGateMuted

/-! A high output drives its own later copies. Remove just this
one bit on the generated tape. At each later corresponding round
the two false operands recur but the output gate never rises again.
Later comparisons use the changed execution's own sweep starts. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Gate
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase)
open Weft (Port)
set_option Elab.async false
set_option maxRecDepth 12000

theorem chosen (r : Nat) : bit 1 (3*r+1) 2=true := by
  have h : clock (3*r+1)=1 := Fin.ext (show (3*r+1)%3=1 by omega)
  rw [bit,h]
  rfl

theorem cutEq (r : Nat) : cut (front false false) (3*r+1) 2=third r := by
  have h : clock (3*r+1)=1 := Fin.ext (show (3*r+1)%3=1 by omega)
  rw [cut,localAt,h,show test 1 2=3 from rfl,front,layerCons,layerCons,
    List.length_append,List.length_append,slotWidth,show layer [] _=[] from rfl,List.length_nil,
    show (digit false).val=0 from rfl,third]
  omega

def trace (r j : Nat) (w : Tape) := trail (front false false) w 1 (3*r+1) j
def stockAt (r : Nat) := (3*r+1)/3+stock 1 (clock (3*r+1))

variable {x : Word} {j r : Nat} {d : Digit} {w : Tape}

theorem changed (h : phase j=4)
    (p : line source x j=(layer (wire false false (d::w)) (3*r+1)).set (third r) false)
    (m : Nat) :
    let a := trace r j (d::w) (3*m+1)
    let b := trace r j (d::w) (3*m+2)
    let u := r+m+1
    Write x (a+first u) 2 false ∧ Write x (a+second u) 2 false ∧
      Write x (b+third u) 2 false := by
  rw [←cutEq,show wire false false (d::w)=front false false++1::d::w from rfl] at p
  have a := future h (chosen r) p (3*m+1)
  have b := future h (chosen r) p (3*m+2)
  unfold missing at a b
  rw [show 3*r+1+1+(3*m+1)=3*(r+m+1) by omega] at a
  rw [show 3*r+1+1+(3*m+2)=3*(r+m+1)+1 by omega] at b
  have g := quietInputs (a:=false) (b:=false) (m:=stockAt r) (w:=d::w)
    (r:=r+m+1) a.1 a.2
  have u : 0<stockAt r := by unfold stockAt stock;omega
  exact ⟨g.1,g.2,quietOutput (a:=false) (b:=false) (d:=d) (w:=w) (r:=r+m+1) u b.1 b.2⟩

variable (c : Port) (x y : Word)

theorem suppress (e : c.accept x=false) (g : c.code x y=raw (wire false false (d::w))) (r : Nat) :
    let v := wire false false (d::w)
    let j := sweep c x y v (3*r+1)
    let page := line source (Weft.seed c.task x y) j
    let edited := page.set (third r) false
    Seen c x y (j+third r) 2 true ∧ page[third r]?=some true ∧
    (∃z,line source z j=edited) ∧
    ∀z,line source z j=edited → ∀m,
      let a := trace r j (d::w) (3*m+1)
      let b := trace r j (d::w) (3*m+2)
      let u := r+m+1
      Write z (a+first u) 2 false ∧ Write z (a+second u) 2 false ∧
        Write z (b+third u) 2 false := by
  have q := turn (initial c x y e g) (3*r+1)
  refine ⟨(repeated c x y e g r).2.2.2.2,?_,⟨_,(Fifo.Spool.restart _ _ 0).1⟩,?_⟩
  · dsimp only [sweep]
    rw [q.2,←cutEq,show wire false false (d::w)=front false false++1::d::w from rfl,
      mark,chosen]
  intro z u m
  dsimp only [sweep] at u
  rw [q.2] at u
  exact changed q.1 u m

end Rule30.ForwardLoom.Bobbin.Trit.Gate
