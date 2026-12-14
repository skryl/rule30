import Rule30.WatchHeadRatesGrowth

/-!
A separate one-hot position for each number in the hidden tape,
plus arbitrary spare data. Each group of eight records carries
four marker slots and one payload slot. The two infinite ends of
the installed row are independent of the data.
-/
namespace Rule30.HeadRates
open Quad.Hidden (bank blank)

def tape (a : Amounts) (p : List Bool) : Row := fun j =>
  if j<0 then false
  else if h : (j%8).toNat<4 then decide ((j/8).toNat=a ⟨_,h⟩)
  else if j%8=7 then p[(j/8).toNat]?.getD false else false

def size (a : Amounts) (p : List Bool) := a 0+a 1+a 2+a 3+p.length+1

def mark (i : Lane) (k : Nat) : Int := 372*(8*↑k+↑i.val)+328
def spare (k : Nat) : Int := 372*(8*↑k+7)+328

variable (a : Amounts) (p : List Bool)

theorem marker (i : Lane) (k : Nat) :
    bank (tape a p) (mark i k)=decide (k=a i) := by
  have h := i.isLt
  change i.val<4 at h
  have u : ((8*(k:Int)+↑i.val)%8).toNat=i.val := by omega
  have t : ((8*(k:Int)+↑i.val)/8).toNat=k := by omega
  rw [mark,Quad.Hidden.data]
  simp [tape,u,t,h,show ¬8*(k:Int)+↑i.val<0 by omega]

theorem data (k : Nat) :
    bank (tape a p) (spare k)=p[k]?.getD false := by
  have u : (8*(k:Int)+7)%8=7 := by omega
  have t : ((8*(k:Int)+7)/8).toNat=k := by omega
  rw [spare,Quad.Hidden.data]
  simp [tape,u,t,show ¬8*(k:Int)+7<0 by omega]

theorem enough (i : Lane) : a i<size a p := by
  have h : ∀ i : Lane, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
  rcases h i with e|e|e|e <;> rw [e,size] <;> omega

theorem bounded (j : Int) (out : j<0 ∨ ↑(8*size a p:Nat)≤j) :
    tape a p j=false := by
  rw [tape]
  split
  · rfl
  split
  · next h =>
      have u := enough a p ⟨_,h⟩
      exact decide_eq_false (by omega)
  split
  · have u : p.length≤(j/8).toNat := by unfold size at out;omega
    rw [List.getElem?_eq_none u];rfl
  rfl

def seed (s : State) (p : List Bool) : Row := fun j =>
  if j< -26 then decide (j= -27)
  else if j<0 then s.bits.word.testBit (j+26).toNat
  else bank (tape s.a p) j

theorem initial (s : State) :
    Center.Edge (seed s p) (-27) ∧ Port (seed s p) (tape s.a p) s.bits := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [seed,if_pos (by decide),decide_eq_true rfl]
  · intro i hi
    rw [seed,if_pos (by omega),decide_eq_false (by omega)]
  · intro i hi
    rw [seed,if_neg (by omega),if_pos (by omega),show (-26+↑i+26:Int).toNat=i by omega]
  intro i hi
  rw [seed,if_neg (by omega),if_neg (by omega)]

theorem exteriors (s : State) :
    (∀ j< -27, seed s p j=false) ∧
    (∀ j≥(372:Int)*↑(8*size s.a p:Nat), seed s p j=bank blank j) ∧
    ∀ j, bank blank (j+372)=bank blank j := by
  refine ⟨(initial p s).1.2,?_,Quad.Hidden.periodic⟩
  intro j hi
  rw [(initial p s).2.high _ (by omega)]
  exact Quad.Hidden.finite (bounded s.a p) _ (Or.inr hi)

end Rule30.HeadRates
