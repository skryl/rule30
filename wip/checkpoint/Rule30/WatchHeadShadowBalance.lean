import Rule30.WatchHeadShadowCopy

/-! A single XOR field changes the arrival count while every
cell below its cut stays fixed. At release the old amount has a
second representation in that lower region. The subsequent local
gate uses a high-order bit while the next program has been active
since the original zero decision. -/
namespace Rule30.HeadShadow
open Packet Plan.Packed Ruler HeadChip HeadFork
open HeadLift (beat drive belt Rail Quiet)
open Quad.Glider.Courier (Below paste)

def field (n k : Nat) (l : k≤n) (as : Script) (us : Program) : Code :=
  ⟨false,compareAt n k l::as,us⟩

def bank (n : Nat) (as : Script) (us : Program) (g : HeadFork.valid false as) : Receiver :=
  ⟨0-962*↑(2*n+1:Nat),as,us,g⟩

variable {as : Script} {us : Program} {n k i : Nat}

theorem cut (l : k≤n) (g : HeadFork.valid false as) :
    after (compareAt n k l) 0 as us g=bank n as us g := by
  rw [after,Stage.start,(compareAt n k l).size]
  rfl

theorem common (g : HeadFork.valid false as) {r : Nat} (l : k≤n) (b : r≤n)
    (t : Int) (h : t<(bank n as us g).j) :
    (field n k l as us).seed t=(field n r b as us).seed t := by
  apply lowerIndependent (compareAt n k l) (compareAt n r b) false false as us rfl t
  rw [Stage.start,(compareAt n k l).size]
  exact h

theorem valid (g : ∀ q,HeadFork.valid q as) (l : k≤n) :
    (field n k l as us).valid := by
  rw [Code.valid,field]
  exact And.intro (comparison n k l).1 (g _)

theorem stored (g : HeadFork.valid false as) (l : k≤n) (w : Nat) :
    let b := bank n as us g
    let x := (field n k l as us).seed
    let t := HeadGauge.ticksAt n
    frame x (t+1) (b.j-1)=decide (k=0) ∧
    frame x (t+15*k+1) (b.j-1)=true ∧
    b.count (frame x (t+15*k)) w=k%2^w := by
  have u : Running (field n k l as us).seed 0 false (compareAt n k l::as) us :=
    (field n k l as us).ready
  have d := comparison n k l
  have a := firstWrite u.entry d.1
  have f := captured u d.1 g k w (by rw [d.2.1];exact Nat.le_refl _)
  have r := (u.residue d.1 k (by rw [d.2.1];exact Nat.le_refl _)).2.1.raw
  rw [d.2.2.1,Stage.start,(compareAt n k l).size] at a
  rw [cut l g] at f
  rw [d.2.1,Stage.exit,Stage.start,(compareAt n k l).size,
    show (0:Int)-962*↑(2*(compareAt n k l).radius+1:Nat)-4+3=
      0-962*↑(2*(compareAt n k l).radius+1:Nat)-1 by omega,decide_eq_true rfl] at r
  exact ⟨a,r,f⟩

theorem addressed (g : HeadFork.valid false as) (v : Pair (bank n as us g) i)
    (m : Nat) (l : 2^i*m≤n) :
    let x := (field n (2^i*m) l as us).seed
    let y := frame x (HeadGauge.ticksAt n+15*(2^i*m))
    Copied y (bank n as us g) i m v := by
  have h : Running (field n (2^i*m) l as us).seed 0 false
      (compareAt n (2^i*m) l::as) us := (field n (2^i*m) l as us).ready
  have f := comparison n (2^i*m) l
  have a := shadow h f.1 g (t:=15*(2^i*m)) (by rw [f.2.1];exact Nat.le_refl _)
  have h' : Below (frame (field n (2^i*m) l as us).seed (HeadGauge.ticksAt n+15*(2^i*m)))
      ((after (compareAt n (2^i*m) l) 0 as us g).phase (2^i*m))
      (after (compareAt n (2^i*m) l) 0 as us g).j := a
  rw [cut l g] at h'
  exact copied v h'

theorem powers (g : HeadFork.valid false as) (l : (bank n as us g).width+233≤i) :
    ∃ v : Pair (bank n as us g) i,∀ m,∀ b : 2^i*m≤n,
      Copied (frame (field n (2^i*m) b as us).seed (HeadGauge.ticksAt n+15*(2^i*m)))
        (bank n as us g) i m v := by
  obtain ⟨v⟩ := paired _ _ l
  exact ⟨v,addressed g v⟩

end Rule30.HeadShadow
