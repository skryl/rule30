import Rule30.TrackLyricAge
import Rule30.TrackLyricCollision

/-! One eight-rule table already defeats every periodic slot mask on
the unshifted optional dates. Even comparing equal calendar ranks and
equal program phases arbitrarily late leaves a collision. The example
uses the generic ongoing interface and makes no claim about latch images. -/
namespace Rule30.TrackLyric.Slew
open Rotor.Front.Pair.Compass
open Queue (body)
open HiddenTile.Ivy.Fifo (Word line)
open TrackDuet (blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000

def nominal (P : CTS.Program) (u : Word) (k : Nat) := 7*2^40*Z P u k+5

theorem date (P : CTS.Program) (u : Word) (k : Nat) :
    optional (Z P u k)=blockTime*nominal P u k := by
  unfold nominal optional TrackAria.beginAt TrackAria.S blockTime
  omega

def copies : CTS.Program := ⟨8,by decide,fun _ => [true]⟩

theorem steady (n k : Nat) :
    line copies (List.replicate (n+1) true) k=List.replicate (n+1) true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [HiddenTile.Ivy.Fifo.tick,ih,List.replicate_succ]
    change List.replicate n true++[true]=true::List.replicate n true
    rw [← List.replicate_succ',List.replicate_succ]

theorem continues (n : Nat) : Ongoing copies (List.replicate (n+1) true) := by
  intro k
  rw [steady,List.replicate_succ]
  simp

theorem unshifted (p cut : Nat) (hp : 0<p) :
    ∃u v i j,Ongoing copies u ∧ Ongoing copies v ∧ cut≤i ∧ cut≤j ∧
      i%8=j%8 ∧ slot copies u i=slot copies v j ∧
      (line copies u i).length≤10 ∧ 10<(line copies v j).length ∧
      nominal copies u i%p=nominal copies v j%p := by
  obtain ⟨n,l,e,y⟩ := collision p hp
  let v := List.replicate (n+1) true
  let j := cut+48*p
  have same : slot copies [true] (j+n)=slot copies v j := by
    simp [slot,offset,v]
    omega
  have t : line copies [true] (j+n)=[true] := steady 0 _
  have r : line copies v j=v := steady n _
  refine ⟨[true],v,j+n,j,continues 0,continues n,?_,?_,?_,same,?_,?_,?_⟩
  · unfold j;omega
  · unfold j;omega
  · omega
  · rw [t];decide
  · rw [r];simp [v];omega
  have b := indexLarge (slot copies v j)
  have room : 48*p≤6*index (slot copies v j) := by
    unfold slot j at *
    omega
  have z : Z copies v j%p=Z copies [true] (j+n)%p := by
    rw [Z,Z,same,t,r,Queue.formula,Queue.formula]
    unfold v
    rw [List.replicate_succ]
    exact y _ room [true]
  unfold nominal
  rw [Nat.add_mod, Nat.add_mod (7*2^40*Z copies v j), Nat.mul_mod,
    Nat.mul_mod (7*2^40) (Z copies v j),z]

end Rule30.TrackLyric.Slew
