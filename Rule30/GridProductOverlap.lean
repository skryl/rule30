import Rule30.GridProductMask

/-!
Start at the actual Peres output and sample the same site every
two ticks. The previous generated bit, the next two untouched input
digits and three polarities determine the new sample. A common set
of polarities suffices as those three arguments range independently
over all eight possibilities.
-/
namespace Rule30.Grid.Product
open Wire (Digits)
open Wire.Peres (Data index)
open Wire.Stream (install beginTime)

def tick (m j : Nat) := beginTime m+2*j
def sample (m : Nat) (p : Data) (w : Digits) (j : Nat) :=
  run (install m p w) (tick m j) 1

theorem start (m : Nat) (p : Data) (w : Digits) :
    sample m p w 0=(p.d ^^ (p.b && p.c)) :=
  (Wire.Stream.first_link m p w).2.1

theorem odd (m j : Nat) : tick m j%2=1 := by unfold tick beginTime index;omega

theorem literal (m : Nat) (p : Data) (w : Digits) (k : Nat) :
    let r := (-↑(beginTime m+k):Int)
    install m p w r=(Wire.Beat.clock 0 r ^^ w k) := by
  dsimp only
  rw [install,Wire.Beat.literal,beginTime,(Wire.Peres.literal _ _ _).2]

theorem prefix_same (m : Nat) (p : Data) {w v : Digits} {j : Nat}
    (h : ∀ k,k+1<2*j → v k=w k) :
    ∀ i>1-(↑(tick m j):Int),install m p v i=install m p w i := by
  intro i l
  unfold tick beginTime at l
  unfold install Wire.Beat.load Wire.Peres.put
  dsimp only
  split
  · split
    · rfl
    split
    · rfl
    split
    · rfl
    split
    · rfl
    split
    · rfl
    rw [h _ (by omega)]
  rfl

def rebase (s : Mask) (j k : Bool) : Mask :=
  ⟨s.left,j ^^ s.right,k ^^ s.target⟩

theorem absorbs (s : Mask) (a b c u v : Bool) :
    applyGate s a (u ^^ b) (v ^^ c)=applyGate (rebase s u v) a b c := by
  have g : ∀ a b c u v r t p : Bool,
      applyGate ⟨r,t,p⟩ a (u ^^ b) (v ^^ c)=
        applyGate (rebase ⟨r,t,p⟩ u v) a b c := by decide
  exact g a b c u v s.left s.right s.target

/-- Fix only the portion of the tape strictly before the digit that
supplies the current sample. The fresh data and the current sample
may all vary, with no change in the three polarities. -/
theorem overlap (m : Nat) (p : Data) (w : Digits) (j : Nat) :
    ∃ s : Mask,∀ v : Digits,(∀ k,k+1<2*j → v k=w k) →
      sample m p v (j+1)=applyGate s (sample m p v j) (v (2*j)) (v (2*j+1)) := by
  let t := tick m j
  let i := (1-↑t:Int)
  let u := Wire.Beat.clock 0 (i-1)
  let z := Wire.Beat.clock 0 (i-2)
  refine ⟨rebase (mask (install m p w) i t) u z,?_⟩
  intro v h
  have f := uniform (i:=i) (t:=t) (odd m j) (prefix_same m p h)
  rw [show i+↑t=(1:Int) by unfold i;omega] at f
  have b : install m p v (i-1)=(u ^^ v (2*j)) := by
    unfold u
    rw [show i-1= -↑(beginTime m+2*j) by unfold i t tick;omega]
    exact literal _ _ _ _
  have c : install m p v (i-2)=(z ^^ v (2*j+1)) := by
    unfold z
    rw [show i-2= -↑(beginTime m+(2*j+1)) by unfold i t tick;omega]
    exact literal _ _ _ _
  rw [b,c,absorbs] at f
  rw [sample,show tick m (j+1)=t+2 by unfold t tick;omega]
  exact f

/-- At positive indices the immediately preceding literal bit can
reverse the current sample, keeping the earlier prefix fixed. -/
theorem prior (m : Nat) (p : Data) {w v : Digits} {j : Nat} (l : 0<j)
    (h : Wire.Head.differs w v (2*j-1)) :
    sample m p w j≠sample m p v j := by
  have u := (Wire.Stream.every m p h).2.1
  rw [show beginTime m+(2*j-1)+1=tick m j by unfold tick;omega] at u
  exact u

theorem initial (m : Nat) (b c d : Bool) (w : Digits) :
    let p : Data := ⟨b,c,d⟩
    let s : Mask := ⟨c,decide (m%2=1) ^^ (!b && !c),false⟩
    sample m p w 1=applyGate s (sample m p w 0) (w 0) (w 1) := by
  let p : Data := ⟨b,c,d⟩
  let a : Wire.Five.Tape := ⟨p,w 0,w 1⟩
  have q := Wire.Peres.literal m p w
  have h : Wire.Five.Packet (Wire.Peres.put m p w) m a := ⟨q.1,q.2 0,q.2 1⟩
  have e : sample m p w 1=Wire.Five.result (Wire.Five.adjust a m) :=
    (Wire.Five.effect h).2
  have f : ∀ b c d e f r : Bool,
      Wire.Five.result ⟨⟨b,c,d⟩,e ^^ r,f⟩=
        applyGate ⟨c,r ^^ (!b && !c),false⟩ (d ^^ (b && c)) e f := by decide
  dsimp only
  rw [start]
  exact e.trans (f _ _ _ _ _ _)

end Rule30.Grid.Product
