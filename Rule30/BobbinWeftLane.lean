import Rule30.BobbinWeftBranch

/-! At common source indices for each public pair of lengths, every
payload bit becomes the actual deciding head again, and returns. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word line table)
open Fifo (phase)
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxRecDepth 12000

variable (p : Task) (x y : Word)

def count := p.fields.length+1
def choose (i r : Nat) := decision (entry p x y) (count p) i r
def answer (i r : Nat) := receipt (entry p x y) (count p) i r
def Head (j : Nat) (b : Bool) := ∃ v,line source (seed p x y) j=b::v

theorem arityData : (data p x y).length=count p := by
  rw [data,List.length_cons,fields];rfl

theorem split {w : Word} {i : Nat} {b : Bool} (h : w[i]?=some b) :
    ∃ l v,w=l++b::v ∧ l.length=i := by
  induction w generalizing i with
  | nil => simp at h
  | cons a w ih =>
    cases i with
    | zero => exact ⟨[],w,by simp at h;rw [h];rfl,rfl⟩
    | succ i =>
      obtain ⟨l,v,e,s⟩ := ih (i:=i) h
      exact ⟨a::l,v,by rw [e];rfl,by rw [List.length_cons,s]⟩

variable {i : Nat} {b : Bool}

theorem sequential (h : (data p x y)[i]?=some b) (r : Nat) :
    entry p x y+r≤choose p x y i r ∧ choose p x y i r+1<answer p x y i r ∧
      answer p x y i r<choose p x y i (r+1) := by
  obtain ⟨u,_⟩ := List.getElem?_eq_some_iff.mp h
  rw [arityData] at u
  exact ordered _ _ _ _ u

theorem real (mode : p.raw=false) (e : p.accept x=false) (h : (data p x y)[i]?=some b) (r : Nat) :
    let j := choose p x y i r
    let k := answer p x y i r
    phase j=2 ∧ Head p x y j b ∧ Head p x y k b ∧
      ∃ l v,data p x y=l++b::v ∧ l.length=i ∧
        line source (seed p x y) j=b::(remaining r b v++done r l) ∧
        line source (seed p x y) (j+1)=(remaining r b v++done r l)++(if b then X else []) := by
  obtain ⟨l,v,f,s⟩ := split h
  have u := loaded p x y mode e
  rw [f] at u
  have g := feedback u r
  dsimp only at g
  rw [←f,arityData,s] at g
  refine ⟨g.1,⟨_,g.2.1⟩,?_,l,v,f,s,g.2.1,g.2.2.1⟩
  have z : (line source (seed p x y) (answer p x y i r)).head?=some b := g.2.2.2
  cases q : line source (seed p x y) (answer p x y i r) with
  | nil => rw [q] at z;contradiction
  | cons a w =>
    rw [q] at z
    have d : a=b := Option.some.inj z
    exact ⟨w,by rw [q,d]⟩

theorem recurrent (mode : p.raw=false) (e : p.accept x=false) (h : (data p x y)[i]?=some b) (r : Nat) :
    let j := choose p x y i r
    let k := answer p x y i r
    r<time p x y j ∧ time p x y (j+1)<time p x y k ∧
      time p x y k<time p x y (choose p x y i (r+1)) ∧
    table source j=X ∧
    ∃ u v,seen p x y j (b::u) ∧ seen p x y (j+1) (u++(if b then X else [])) ∧
      seen p x y k (b::v) := by
  obtain ⟨a,_,⟨v,t⟩,l,w,_,_,f,s⟩ := real p x y mode e h r
  obtain ⟨u,d,g⟩ := sequential p x y h r
  have q : r<choose p x y i r := by unfold entry at u;omega
  have m := forever p x y e
  exact ⟨Nat.lt_of_lt_of_le q (elapsed p x y e _),earlier _ _ _ (m _) d,
    earlier _ _ _ (m _) g,phaseX a,_,v,read _ _ _ (m _) f,read _ _ _ (m _) s,read _ _ _ (m _) t⟩

end Rule30.ForwardLoom.Bobbin.Weft
