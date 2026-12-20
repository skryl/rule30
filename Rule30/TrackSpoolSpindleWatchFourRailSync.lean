import Rule30.TrackSpoolSpindleWatchFourRailRun

/-!
The synchronization proof works at every phase of the carrier.
A finite change, pulled back for any finite duration, still has
finite western support. No input-dependent spatial period is needed.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail
open Ruler (frame)
set_option maxRecDepth 6800
set_option maxHeartbeats 6500000

def Same (x y : Row) (b : Int) := ∀i,i<b → x i=y i
def Lock (x : Row) (p : Int) := x p=false ∧ x (p+1)=true ∧ x (p+2)=false

theorem anchor (j b : Int) (n : Nat) :
    ∃p,b-336≤p ∧ p+2<b ∧ Lock (frame (base j) n) p := by
  let u := n%9
  let s := j-↑(16*(n/9):Nat)
  let r := pin u
  let p := b-3-((b-3-s-↑r)%334)
  have a : r<16 ∧ (phase u).testBit r=false ∧ (phase u).testBit (r+1)=true ∧
      (phase u).testBit (r+2)=false := facts.2.2.2.2 ⟨u,by unfold u;omega⟩
  refine ⟨p,by unfold p;omega,by unfold p;omega,?_⟩
  rw [wave]
  change line u (p-s)=false ∧ line u (p+1-s)=true ∧ line u (p+2-s)=false
  unfold line
  rw [show ((p-s)%334).toNat=r by unfold p;omega,
    show ((p+1-s)%334).toNat=r+1 by unfold p;omega,
    show ((p+2-s)%334).toNat=r+2 by unfold p;omega]
  exact a.2

theorem undo (x : Row) (i : Int) : x i=(frame x 1 i ^^ (x (i+1) || x (i+2))) := by
  rw [single]
  cases x i <;> cases x (i+1) <;> cases x (i+2) <;> rfl

theorem Lock.one {x : Row} {p : Int} (h : Lock (frame x 1) p) : x p=true := by
  rw [undo x p,h.1,undo x (p+1),h.2.1,show p+1+1=p+2 by omega,undo x (p+2),h.2.2,
    show p+1+2=p+3 by omega,show p+2+1=p+3 by omega]
  cases x (p+3) <;> cases x (p+2+2) <;> rfl

variable {x y : Row} {b j p : Int} {n : Nat}

theorem identical (h : Same (frame x 1) (frame y 1) b)
    (a : Lock (frame y 1) p) (l : p+2<b) : Same x y p := by
  have g : Lock (frame x 1) p :=
    ⟨(h _ (by omega)).trans a.1,(h _ (by omega)).trans a.2.1,(h _ l).trans a.2.2⟩
  have f (k : Nat) : x (p-↑k)=y (p-↑k) ∧ x (p-↑k-1)=y (p-↑k-1) := by
    induction k with
    | zero =>
      rw [Int.natCast_zero,Int.sub_zero]
      refine ⟨g.one.trans a.one.symm,?_⟩
      rw [undo x (p-1),undo y (p-1),h _ (by omega),show p-1+1=p by omega,g.one,a.one]
      simp
    | succ k ih =>
      rw [show p-↑(k+1)=p-↑k-1 by omega]
      refine ⟨ih.2,?_⟩
      rw [undo x,undo y,h _ (by omega),show p-↑k-1-1+1=p-↑k-1 by omega,
        show p-↑k-1-1+2=p-↑k by omega,ih.2,ih.1]
  intro i r
  have z := (f (p-i).toNat).1
  rwa [show p-↑(p-i).toNat=i by omega] at z

theorem restore (h : Same (frame x n) (frame (base j) n) b) :
    Same x (base j) (b-↑(336*n:Nat)) := by
  induction n generalizing b with
  | zero =>
    rw [Ruler.origin,Ruler.origin] at h
    rw [Nat.mul_zero,Int.natCast_zero,Int.sub_zero]
    exact h
  | succ n ih =>
    obtain ⟨p,r,l,a⟩ := anchor j b (n+1)
    rw [Ruler.add,Ruler.add (base j)] at h
    rw [Ruler.add] at a
    intro i f
    exact ih (identical h a l) i (by omega)

theorem fixed (h : Same (frame x (9*n)) (base (-↑(16*n:Nat))) b) :
    Same x (base 0) (b-↑(3024*n:Nat)) := by
  have y := epochs 0 n
  rw [Int.zero_sub] at y
  rw [←y] at h
  rw [show 3024*n=336*(9*n) by omega]
  exact restore h

end Rule30.TrackSpool.Spindle.Watch.Four.Rail
