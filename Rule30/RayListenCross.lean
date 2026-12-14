import Rule30.RayListenLocal

/-!
A simultaneous crossing theorem on one autonomous orbit. It does not
require any right boundary condition. Exactly fifteen of the sixteen
pairs of masks appear for every starting pair of raw observations.
-/
namespace Rule30.Listen
open Ruler (frame)
open Transit.Sync (width wall)
open Transit.Instruction.Packed (fold)
open Center (Edge)

namespace Packed
variable {w n i : Nat} {f : Nat → Nat} {a b c d : Bool}

private theorem residue (h : (fold w n).testBit i=true) :
    ∃ z, w.testBit (i+32*z)=true := by
  induction n generalizing w with
  | zero =>
    rw [fold,Nat.testBit_and,Bool.and_eq_true] at h
    exact ⟨0,h.1⟩
  | succ n ih =>
    rw [fold] at h
    obtain ⟨z,q⟩ := ih h
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at q
    rcases q with left|right
    · exact ⟨z,left⟩
    exact ⟨2^n+z,by rwa [show i+32*(2^n+z)=32*2^n+(i+32*z) by omega]⟩

private theorem find (h : (classes f n).testBit i=true) :
    ∃ t, t<n ∧ 32-2*t≤i ∧ (f (wall t)).testBit (i-(32-2*t))=true := by
  induction n with
  | zero => simp [classes] at h
  | succ n ih =>
    rw [classes,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft] at h
    rcases h with l|r
    · obtain ⟨t,u,g,p⟩ := ih l
      exact ⟨t,by omega,g,p⟩
    rw [Bool.and_eq_true,decide_eq_true_eq] at r
    exact ⟨n,by omega,r⟩

theorem hit (p z : Nat) (hz : z<2) (s u : Bool) (legal : Legal a b c d) :
    ∃ k, (window (wall (p+k)) s u a b c d).testBit (z+2*k)=true := by
  let r := (z+32-2*(p%16))%32
  have small : r<32 := by unfold r;omega
  have q := congrArg (fun w : Nat => w.testBit r) (checked s u a b c d legal)
  simp only [seen,Plan.Packed.ones_bit,decide_eq_true small] at q
  obtain ⟨v,g⟩ := residue q
  obtain ⟨t,hi,lo,got⟩ := find g
  let j := r+32*v-(32-2*t)
  let k := j/2
  have eq : j=z+2*k := by unfold k j r;omega
  have md : (p+k)%16=t%16 := by unfold j r at eq;omega
  have w : wall (p+k)=wall t := by rw [wall,wall,md]
  exact ⟨k,by rwa [w,← eq]⟩

end Packed

variable {x : Row} {l j : Int} {t n m : Nat} {s u a b c d : Bool}

def Two (x : Row) (j : Int) (t : Nat) (s u a b c d : Bool) :=
  slots x j t=(s,u) ∧ Choice x j t (lag a b) a b ∧
    Choice x j (t+1+lag a b) (lag c d) c d

theorem Choice.fromShift (v : Choice (frame x t) j m n a b) :
    Choice x j (t+m) n a b := by
  obtain ⟨⟨h,f,e⟩,val,y⟩ := v
  refine ⟨⟨?_,?_,?_⟩,?_,y⟩
  · unfold Available;rw [Ruler.add];exact h
  · intro i lt
    rw [Nat.add_assoc,Nat.add_assoc,Ruler.add,← Nat.add_assoc];exact f i lt
  · unfold Available;rw [Nat.add_assoc,Nat.add_assoc,Ruler.add,← Nat.add_assoc];exact e
  rw [Ruler.add];exact val

theorem crossing (e : Edge x l) (far : j-2+196608≤l) (s u : Bool) (legal : Legal a b c d) :
    ∃ t : Nat, l≤j-2+2*t ∧ j-2+2*t+16≤l+width ∧ Two x j t s u a b c d := by
  let t := ((l-(j-2)+1)/2).toNat
  let z := (j-2+2*t-l).toNat
  have late : 98304≤t := by unfold t;omega
  have small : z<2 := by unfold z t;omega
  have eq : j-2+2*t=l+z := by unfold z t;omega
  obtain ⟨p,h⟩ := Transit.Sync.synchronized e late
  obtain ⟨k,hit⟩ := Packed.hit p z small s u legal
  obtain ⟨fit,ready⟩ := Packed.realize hit
  have copy := h.after e (Nat.le_refl _) k
  have y := ready (x:=frame x (t+k)) (j:=j) (by
    intro i lt
    rw [← copy _ (by omega),frame]
    congr 1
    omega)
  refine ⟨t+k,by omega,by omega,?_,y.2.1.fromShift,?_⟩
  · simpa only [slots,Ruler.origin,← Ruler.add] using y.1
  · rw [Nat.add_assoc (t+k)]
    exact y.2.2.fromShift

theorem exact_table (e : Edge x l) (far : j-2+196608≤l) (s u a b c d : Bool) :
    (∃ t n m, slots x j t=(s,u) ∧ Choice x j t n a b ∧ Choice x j (t+1+n) m c d) ↔
    Legal a b c d := by
  constructor
  · rintro ⟨_,_,_,_,v,w⟩
    exact allowed v w
  · intro legal
    obtain ⟨t,_,_,y⟩ := crossing e far s u legal
    exact ⟨t,_,_,y⟩

theorem Two.results (h : Two x j t s u a b c d) :
    let z := t+1+lag a b
    slots x j z=(u ^^ b,s ^^ a) ∧
    slots x j (z+1+lag c d)=(s ^^ a ^^ d,u ^^ b ^^ c) := by
  have q := h.2.1
  have r := h.2.2
  dsimp only
  rw [r.1.transfer,q.1.transfer,h.1,q.2.1,q.2.2,r.2.1,r.2.2]
  exact ⟨rfl,rfl⟩

end Rule30.Listen
