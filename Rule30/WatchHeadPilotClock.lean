import Rule30.WatchHeadPilot

/-!
A cone of 202 known sites certifies the 26-tick return of the
entire right portion. The odd component is invisible to every
site strictly below the source, including during the clock period.
Five adjacent raw sites distinguish all thirteen strobe phases.
-/
namespace Rule30.HeadPilot
open Packet (Has agree evolve)
open Ruler (frame same)
open Quad.Glider (after)
open Rotor.Front.Pair.Compass

def word : Nat :=
  0x19fb5dc7f382511a0731f6eac276848a99e4b3f6bb8fe704a2340e63edd584ed091533c905

theorem tail_period (j : Int) : tail (j+143)=tail j := by
  rw [tail,tail,show (j+143-7)%143=(j-7)%143 by omega]

theorem support : Has seed 0 202 word := by
  have g : ∀ i : Fin 202,word.testBit i.val=seed (0+↑i.val) := by decide +kernel
  exact fun i hi => g ⟨i,hi⟩

theorem cycle (j : Int) (a : 7≤j) : seed (j+143)=seed j := by
  rw [seed,if_neg (by omega),if_neg (by omega),seed,if_neg (by omega),if_neg (by omega),tail_period]

theorem ends (t : Nat) (j : Int) (a : 7≤j) :
    frame seed t (j+143)=frame seed t j := by
  induction t generalizing j with
  | zero => rw [Ruler.origin,cycle j a]
  | succ t ih =>
    rw [tick,tick,show j+143+1=j+1+143 by omega,show j+143+2=j+2+143 by omega,
      ih _ a,ih _ (by omega),ih _ (by omega)]

theorem reset : ∀ j≥0,frame seed 26 j=seed j := by
  have d : Has (frame seed 26) 0 150 word :=
    (after support 26 (m:=150) (by decide)).replace (Nat.le_refl _) (by decide +kernel)
  have p (i : Nat) : frame seed 26 i=seed i := by
    induction i using Nat.strongRecOn with
    | ind i h =>
      by_cases a : i<150
      · have g := (d i a).symm.trans (support i (by omega))
        rwa [Int.zero_add] at g
      rw [show (i:Int)=↑(i-143:Nat)+143 by omega,ends _ _ (by omega),cycle _ (by omega)]
      exact h _ (by omega)
  intro j a
  have z := p j.toNat
  rwa [show (↑j.toNat:Int)=j by omega] at z

theorem mod26 (t : Nat) (j : Int) (a : 0≤j) :
    frame seed t j=frame seed (t%26) j := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases b : t<26
    · rw [Nat.mod_eq_of_lt b]
    have w : frame seed t j=frame seed (t-26) j := by
      rw [show t=26+(t-26) by omega,Ruler.add]
      rw [same reset _ j a,show 26+(t-26)-26=t-26 by omega]
    rw [w,ih _ (by omega),show (t-26)%26=t%26 by omega]

theorem upper (t j : Nat) (a : j<150) :
    frame seed t (↑j)=(evolve word (t%26)).testBit j := by
  have v := after support (t%26) (m:=150) (by omega) j a
  rw [Int.zero_add] at v
  rw [mod26 _ _ (by omega),v]

theorem drive (t : Nat) :
    frame seed t 0=decide (t%2=0) ∧ (frame seed t 0 || frame seed t 1)=true := by
  have g : ∀ i : Fin 26,(evolve word i.val).testBit 0=decide (i.val%2=0) ∧
      ((evolve word i.val).testBit 0 || (evolve word i.val).testBit 1)=true := by
    decide +kernel
  have p : frame seed t 0=(evolve word (t%26)).testBit 0 := upper t 0 (by decide)
  have r : frame seed t 1=(evolve word (t%26)).testBit 1 := upper t 1 (by decide)
  have z := g ⟨t%26,by omega⟩
  rw [p,r]
  simp only [show t%26%2=t%2 by omega] at z
  exact z

/-- Two distinct right exteriors with exactly the same effect on
every ray through zero, including between successive strobes. -/
theorem lower (t : Nat) (j : Int) (a : j≤0) : frame seed t j=frame flat t j := by
  induction t generalizing j with
  | zero =>
    rw [Ruler.origin,Ruler.origin]
    by_cases d : j=0
    · rw [d];rfl
    rw [seed,if_pos (by omega),flat,decide_eq_false (by omega)]
  | succ t ih =>
    by_cases z : j=0
    · rw [z,(drive _).1,alternating _ _ (by omega)]
      simp;omega
    rw [tick,tick,ih _ a,ih _ (by omega)]
    by_cases e : j= -1
    · rw [e,show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide]
      unfold localRule
      have f : (frame flat t 0 || frame flat t 1)=true := by
        rw [alternating _ _ (by decide),alternating _ _ (by decide),Bool.or_eq_true]
        simp only [decide_eq_true_iff]
        omega
      rw [f,←ih 0 (by decide),(drive _).2]
    rw [ih _ (by omega)]

theorem surrogate (s : Nat) : project (live s)=q.stream s := by
  rw [reference]
  funext i
  rw [project,live]
  split
  · exact lower _ _ (by omega)
  rw [alternating _ _ (by omega),Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
  omega

def pattern (t : Nat) := (evolve word (t%26) >>> 7) &&& 31

theorem display (t : Nat) : five (frame seed t)=pattern t := by
  have g : ∀ i : Fin 26,
      let d := evolve word i.val
      (d.testBit 7).toNat+2*(d.testBit 8).toNat+4*(d.testBit 9).toNat+
        8*(d.testBit 10).toNat+16*(d.testBit 11).toNat=(d >>> 7 &&& 31) :=
    by decide +kernel
  have z (j : Nat) (u : j<150) := upper t j u
  unfold five
  simp only [show frame seed t 7=_ from z 7 (by decide),
    show frame seed t 8=_ from z 8 (by decide),show frame seed t 9=_ from z 9 (by decide),
    show frame seed t 10=_ from z 10 (by decide),show frame seed t 11=_ from z 11 (by decide)]
  exact g ⟨t%26,by omega⟩

theorem read (s : Nat) : marker (live s)=s%13 := by
  have a : ∀ i : Fin 13,lookup (pattern (32*i.val+1))=i.val := by decide +kernel
  have g := a ⟨s%13,by omega⟩
  rw [marker,live,display]
  simp only [pattern,show (32*(s%13)+1)%26=(32*s+1)%26 by omega] at g ⊢
  exact g

end Rule30.HeadPilot
