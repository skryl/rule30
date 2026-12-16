import Rule30.BobbinBoardEarly

/-! The distinction between existence and effective installation.
Every tape containing a high admits a certified receiver after a
fixed silent prefix. Deciding which of two offers will work already
decides source halting. No bound on the source language follows. -/
namespace Rule30.ForwardLoom.Bobbin.BoardBound.Cover
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
open QueueVeto.Compare (Board)
set_option Elab.async false

def raw (m : Nat) (v : Word) := List.replicate m false++true::v
def pad (m : Nat) (v : Word) := raw (85+m) v

def off (m : Nat) (v : Word) : Board :=
  ⟨[(false,true)],83,m+v.length+3,0,by decide⟩

def on (m : Nat) (v : Word) (k : Nat) : Board :=
  ⟨[(true,true)],85+m,v.length+1,k,by simp;omega⟩

variable (m : Nat) (v : Word)

theorem decompose (w : Word) (h : true∈w) : ∃ n x,w=raw n x := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    cases a
    · obtain ⟨n,x,rfl⟩ := ih (by simpa using h)
      exact ⟨n+1,x,rfl⟩
    exact ⟨0,w,rfl⟩

theorem waiting (i : Nat) (l : i≤m) :
    line source (raw m v) i=raw (m-i) v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [tick,ih (by omega),show m-i=m-(i+1)+1 by omega,raw,List.replicate_succ]
    rfl

theorem shifted (i : Nat) :
    line source (pad m v) (85+i)=line source (raw m v) i := by
  induction i with
  | zero =>
    rw [Nat.add_zero,pad,waiting _ _ _ (by omega),show 85+m-85=m by omega]
    rfl
  | succ i ih =>
    have p : table source (85+i)=table source i := by
      change Fifo.birth (Fifo.phase (85+i))=Fifo.birth (Fifo.phase i)
      apply congrArg
      apply Fin.ext
      change (85+i)%5=i%5
      omega
    rw [Nat.add_succ,tick,p,ih,tick]

theorem sameSource : Stops (pad m v) ↔ Stops (raw m v) := by
  constructor
  · rintro ⟨i,h⟩
    refine ⟨i,?_⟩
    rw [←shifted,Nat.add_comm]
    exact Bobbin.blank _ _ _ h
  rintro ⟨i,h⟩
  exact ⟨85+i,by rw [shifted,h]⟩

theorem noPrior (i : Nat) (l : i≤85+m) : line source (pad m v) i≠[] := by
  rw [pad,waiting _ _ _ l]
  simp [raw]

theorem negativeMatch : (off m v).Matches (pad m v) := by
  have p : line source (pad m v) 83=false::false::raw m v := by
    rw [pad,waiting _ _ _ (by omega),show 85+m-83=m+2 by omega]
    rfl
  refine ⟨fun i l => noPrior m v i (by change i<84 at l;omega),⟨_,p⟩,?_⟩
  change (line source (pad m v) 83).length≤m+v.length+3
  rw [p]
  simp [raw]
  omega

theorem positiveMatch (k : Nat) : (on m v k).Matches (pad m v) := by
  have p : line source (pad m v) (85+m)=true::v := by
    rw [pad,waiting _ _ _ (Nat.le_refl _),Nat.sub_self]
    rfl
  refine ⟨fun i l => noPrior m v i (Nat.le_of_lt_succ l),⟨v,p⟩,?_⟩
  change (line source (pad m v) (85+m)).length≤v.length+1
  rw [p,List.length_cons]
  exact Nat.le_refl _

theorem negative : (off m v).Witness (pad m v) ↔ ¬Stops (raw m v) := by
  rw [criterion,←sameSource]
  have g : (off m v).good=false := rfl
  simp [g,negativeMatch]

theorem positiveAt (k : Nat) :
    (on m v k).Witness (pad m v) ↔
      line source (raw m v) (m+(price (v.length+1) k).log2)=[] := by
  rw [criterion]
  have g : (on m v k).good=true := rfl
  simp only [g,positiveMatch,true_implies,and_self,iff_true,implies_true,true_and]
  change line source (pad m v) (85+m+(price (v.length+1) k).log2)=[] ↔ _
  rw [Nat.add_assoc,shifted]

theorem positive : (∃ k,(on m v k).Witness (pad m v)) ↔ Stops (raw m v) := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨_,(positiveAt m v k).mp h⟩
  rintro ⟨j,h⟩
  let k := needed m (v.length+1) j
  have l : j≤horizon m (v.length+1) k := (minimum ..).mpr (Nat.le_refl _)
  have d := Bobbin.blank _ _ (horizon m (v.length+1) k-j) h
  rw [Nat.add_sub_of_le l] at d
  exact ⟨k,(positiveAt m v k).mpr d⟩

theorem existsBoard : ∃ b : Board,b.Witness (pad m v) := by
  by_cases h : Stops (raw m v)
  · obtain ⟨k,g⟩ := (positive m v).mpr h
    exact ⟨_,g⟩
  exact ⟨_,(negative m v).mpr h⟩

theorem choice {b : Board} (g : b.Witness (pad m v)) :
    b.good=true ↔ Stops (raw m v) := by
  obtain ⟨_,s,d⟩ := criterion.mp g
  rw [←sameSource]
  exact ⟨fun h => ⟨_,d h⟩,s⟩

end Rule30.ForwardLoom.Bobbin.BoardBound.Cover
