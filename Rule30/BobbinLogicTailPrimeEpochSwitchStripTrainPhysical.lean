import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainAction
import Rule30.BobbinLogicTailPrimeEpochSwitchStripPhysical

/-! The two physical paths. A strip moves east by eight sites per
pass while an eleven-cell register moves west by four. No intervention
or adjustment of the simulated row is used. -/
namespace Rule30.WriteChain.Strip.Head.Train

theorem orbit (v : Word) (m n : Nat) :
    Paint (Rule30.run (seed (pack (line (m+n) v))) (8*m)) (4*m)
      (pack (line n (mail v m))) := by
  obtain ⟨e,t,p⟩ := loop v m n
  rw [←t,←p,←e,←atSite,←Head.run]
  exact running _ _

def row (n : Nat) (e d : Bool) (v : Word) :=
  seed (pack (launch n e d v))

def position (n k : Nat) : Int := 27+12*↑n-4*↑k

private theorem atLine (v : Word) (n j : Nat) :
    atBit (line n v) (12*n+j)=atBit v j := by
  induction n with
  | zero => rw [Nat.mul_zero,Nat.zero_add];rfl
  | succ n ih =>
    rw [line,show 12*(n+1)+j=12*n+j+12 by omega]
    exact ih

theorem migration (n k : Nat) (h : k≤n) (e d : Bool) (v : Word) :
    let x := Rule30.run (row n e d v) (8*(3+k))
    x (position n k+2)=(!e) ∧ x (position n k+9)=result e d k := by
  have p := orbit (pins e d++v) (3+k) (n-k)
  rw [show 3+k+(n-k)=3+n by omega] at p
  obtain ⟨w,q⟩ := held e d v k
  rw [q] at p
  have r (j : Nat) : Rule30.run (row n e d v) (8*(3+k)) (position n k+↑j)=
      atBit (register e (result e d k)++w) j := by
    have a := p.2 (12*(n-k)+j+2)
    rw [show (2:Int)*↑(4*(3+k):Nat)+1+↑(12*(n-k)+j+2:Nat)=position n k+↑j
        by unfold position;omega] at a
    exact a.trans (atLine (register e (result e d k)++w) (n-k) j)
  dsimp only
  exact ⟨r 2,r 9⟩

private theorem painted {w : Word} {k t i : Nat}
    (a : elapsed w k=t) (b : passed w k=i) :
    Paint (Rule30.run (seed (pack w)) t) i (pack (tape w k)) := by
  rw [←a,←b,←atSite,←Head.run]
  exact running _ _

private theorem tap {w : Word} {i : Nat} {x : Row} {d : Bool}
    (h : Paint x i (pack w)) (b : atBit w 2=d) : x (2*↑i+5)=d := by
  have k := h.2 4
  rw [show (2:Int)*↑i+1+↑(4:Nat)=2*↑i+5 by omega] at k
  exact k.trans b

theorem reaches (n : Nat) (e d : Bool) (v : Word) :
    let t := date n
    let p := site n e
    let x := Rule30.run (row n e d v) t
    let b := result e d n
    x (2*↑p+5)=b ∧
      Paint (Rule30.run (row n e d v) (t+(2+b.toNat))) (p+1)
        (pack (tape (launch n e d v) (index n+1))) := by
  obtain ⟨a,b,c,_⟩ := choice n e d v
  obtain ⟨_,g,f,_⟩ := write n e d v
  dsimp only [row]
  exact ⟨tap (painted a b) c,painted g f⟩

end Rule30.WriteChain.Strip.Head.Train
