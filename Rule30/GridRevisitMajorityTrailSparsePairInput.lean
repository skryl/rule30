import Rule30.GridRevisitMajorityTrailSparsePairFlow

/-!
Every command consists of two independent single-site literals. A finite program has blank space to the east. At all widths the western reserve can be set arbitrarily.
-/
namespace Rule30.Grid.Revisit.Majority.Trail.Sparse
open Ruler (frame)
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
set_option Elab.async false
variable {x y : Row} {j i : Int} {n d k p t : Nat}

variable {w : Nat} {f : Program}

def source (w : Nat) (f : Program) (s : Row) : Row := fun j=>
  if j<0 then s j
  else if j%2=0 then input (paired w) (fun k=>(f k).1) j
  else input (paired w) (fun k=>(f k).2) (j-1)

theorem direct (w : Nat) (f : Program) (s : Row) (k : Nat) :
    sample (source w f s) (cell w k)=f k := by
  have l : 0≤cell w k:=nonnegative _ _
  have e : cell w k%2=0 := by unfold cell pin;omega
  rw [sample,source,source,if_neg (by omega),if_pos e,
    if_neg (by omega),if_neg (by omega),show cell w k+1-1=cell w k by omega]
  unfold cell
  rw [raw,raw]

theorem free (w : Nat) (f : Program) (s : Row) (j : Int) (l : 0≤j)
    (a : ∀k,j≠cell w k ∧ j≠cell w k+1) : source w f s j=false := by
  rw [source,if_neg (by omega)]
  split
  · exact blank (fun k=>Ne.symm (a k).1)
  apply blank
  intro k p
  have e : j≠pin (paired w) k+1:=(a k).2;omega

theorem available (w : Nat) (f : Program) (s : Row) (k : Nat) :
    Packet w (source w f s) f k := by
  refine ⟨fun i _=>direct _ _ _ _,?_⟩
  intro i _ j l r
  have a : 0≤cell w i:=nonnegative _ _
  apply free _ _ _ _ (by omega)
  intro m
  rcases Nat.lt_trichotomy i m with t | t | t
  · by_cases e : i+1=m
    · rw [←e];omega
    have g:=apart w (by omega : i+1<m);omega
  · rw [←t];omega
  have g:=apart w t;omega

theorem execute (w : Nat) (f : Program) (s : Row) (k : Nat) :
    sample (frame (source w f s) (tick w k)) 0=value f k ∧
      ∀i : Int,-↑w≤i → i<0 → frame (source w f s) (tick w k) i=s i := by
  obtain ⟨a,b⟩ := (available w f s k).exec
  exact ⟨a,fun i l r=>(b _ l r).trans (if_pos r)⟩

def change (f : Program) (k : Nat) (a : Digit) : Program :=
  fun i=>if i=k then a else f i

theorem edit (w : Nat) (f : Program) (s : Row) (k : Nat) (a : Digit) (j : Int) :
    source w (change f k a) s j=
    if j=cell w k then a.1 else if j=cell w k+1 then a.2 else source w f s j := by
  have l : 0≤cell w k:=nonnegative _ _
  have e : cell w k%2=0 := by unfold cell pin;omega
  have fst : (fun i=>(change f k a i).1)=(fun i=>if i=k then a.1 else (f i).1) := by
    funext i;rw [change];split <;> rfl
  have snd : (fun i=>(change f k a i).2)=(fun i=>if i=k then a.2 else (f i).2) := by
    funext i;rw [change];split <;> rfl
  unfold cell at *
  rw [source,source,fst,snd,flip,flip]
  repeat' first | rfl | omega | split

def program (u : List Digit) : Program := fun j=>u[j]?.getD (false,false)

theorem east (w : Nat) (u : List Digit) (s : Row) (l : cell w (u.length-1)+1<j) :
    source w (program u) s j=false := by
  have t : 0≤cell w (u.length-1):=nonnegative _ _
  by_cases e : ∃k,j=cell w k ∨ j=cell w k+1
  · obtain ⟨k,b⟩:=e
    have h : u.length≤k := by
      by_cases a : k<u.length-1
      · have g:=apart w a;omega
      by_cases z : k=u.length-1
      · rw [z] at b;omega
      omega
    have r:=direct w (program u) s k
    rw [sample,program,List.getElem?_eq_none h] at r
    rcases b with rfl | rfl
    · exact congrArg Prod.fst r
    exact congrArg Prod.snd r
  exact free _ _ _ _ (by omega) (fun k=>⟨fun g=>e ⟨k,Or.inl g⟩,fun g=>e ⟨k,Or.inr g⟩⟩)

end Rule30.Grid.Revisit.Majority.Trail.Sparse
