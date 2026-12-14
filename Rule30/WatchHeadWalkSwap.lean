import Rule30.WatchHeadWalkRead

/-!
The contact intervention at depth two is visible directly in both
raw lower registers. At the second bank choice they are zero in both
runs. The sole differing selector then changes which of the pair
receives one on the next ordinary block.
-/
namespace Rule30.HeadWalk
open Packet (Has agree evolve)
open Plan.Packed (join)
open Quad.Glider (after)
open Ruler (frame)
open HeadContact (Train)

def regs (x : Row) := (x (-5),x (-6))

private theorem full (n : Nat) (u : Nat) (e : panel (n+1) >>> 3=u) :
    Has (source n) (-6) 6 u := by
  intro i hi
  rw [←e,Nat.testBit_shiftRight,panel_all _ _ (by omega),source]
  congr 1
  omega

theorem plain (h : Nat) :
    Has (arrival 0 h) (-6) 6 6 ∧ Has (release 0 h) (-6) 6 0 := by
  have a : send 0 h true=32*h+3 := by
    rw [send,visit,show size (0+1)=4 by decide];simp;omega
  rw [arrival,release,between,a,show size (0+1)=4 by decide]
  constructor <;> apply full
  · rw [panel,show (32*h+3+1)%32=4 by omega];decide +kernel
  rw [panel,show (32*h+3+4+1)%32=8 by omega];decide +kernel

theorem changed (h : Nat) : Has (altered 0 h) (-6) 6 4 := by
  have g := (plain h).1.append (ample (send 0 h true+1))
  have w := after g 2 (m:=194) (by decide)
  have p := after (intervene w 2 true) 94 (m:=6) (by decide)
  have q := p.replace (Nat.le_refl _) (b:=4) (by decide +kernel)
  have a : train.duration 2=2 := by rw [Train.duration,taps.2.2.1]
  have d : train.ray 2= -4 := by rw [Train.ray,taps.2.2.1];rfl
  rw [altered,crossing,show 2*0+2=2 by decide,a,d,
    show train.spacing 2=96 by rfl]
  exact q

private theorem ends {x : Row} {k : Nat} (w : Has x (-6) 6 k) :
    regs x=(k.testBit 1,k.testBit 0) := by
  unfold regs
  exact Prod.ext (w 1 (by decide)).symm (w 0 (by decide)).symm

private theorem acts {x : Row} (e : Bool) (a : ready x) (b : ready (frame x 24))
    (w : Has x (-6) 6 (4*e.toNat)) :
    regs x=(false,false) ∧ regs (frame x 24)=(false,false) ∧
    frame x 24 (-4)=(!e) ∧ regs (frame x 48)=(e,!e) := by
  have g : ∀ v : Bool,agree 6 (evolve (join 1 6 (4*v.toNat) head) 24)
      (pack true true (!v) false false)=true := by decide +kernel
  have p := (after (w.append a) 24 (m:=6) (by decide)).replace (Nat.le_refl _) (g e)
  have y : ∀ v : Bool,agree 6 (evolve (join 1 6 (pack true true (!v) false false) head)
      24) (pack false true (!v) v (!v))=true := by decide +kernel
  have q := (after (p.append b) 24 (m:=6) (by decide)).replace (Nat.le_refl _) (y e)
  rw [show 48=24+24 by decide,Ruler.add]
  have c : frame x 24 (-4)=(pack true true (!e) false false).testBit 2 :=
    (p 2 (by decide)).symm
  rw [ends w,ends p,c,ends q]
  cases e <;> decide

theorem exchange (h : Nat) :
    let x := release 0 h
    let y := altered 0 h
    regs x=(false,false) ∧ regs y=(false,false) ∧
    regs (frame x 24)=(false,false) ∧ regs (frame y 24)=(false,false) ∧
    frame x 24 (-4)=true ∧ frame y 24 (-4)=false ∧
    regs (frame x 48)=(false,true) ∧ regs (frame y 48)=(true,false) := by
  have a : ready (release 0 h) := ready_all _
  have b : ready (frame (release 0 h) 24) := by
    rw [release,←advance];exact ready_all _
  have t := (redirect 0 h).2
  rw [show 2*0+2=2 by decide,show train.ray 2= -4 by rw [Train.ray,taps.2.2.1];rfl] at t
  have c : ready (altered 0 h) := fun i hi => (a i hi).trans (t.2 _ (by omega)).symm
  have d : ready (frame (altered 0 h) 24) :=
    fun i hi => (b i hi).trans ((Ruler.front t 24).2 _ (by omega)).symm
  obtain ⟨l,p,g,y⟩ := acts false a b (plain h).2
  obtain ⟨r,q,z,w⟩ := acts true c d (changed h)
  exact ⟨l,r,p,q,g,z,y,w⟩

end Rule30.HeadWalk
