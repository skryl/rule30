import Rule30.TrackSpoolDuoStrikeControl

/-! Recover the exact physical location of every high in the
displayed first word. The decomposition below is a proof about
the observer's output, not an extra input to the board. -/
namespace Rule30.TrackSpool.Duo.Strike
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
set_option Elab.async false
set_option maxHeartbeats 260000

variable {α : Type} {c : Controller α} {v : List (Sym α)} {q : Bool} {i : Nat}
  {a : Alphabet α} {m : Mode} {x : Row} {z : Int} {w : List α} {s : Sym α}

theorem origin (f : Bool → Sym α → Word) (p : (walk c f q v)[i]?=some true) :
    ∃ l t u j,v=l++t::u ∧ i=(walk c f q l).length+j ∧
      (f (carry c q l) t)[j]?=some true := by
  induction v generalizing q i with
  | nil => contradiction
  | cons b v ih =>
    rw [walk] at p
    by_cases h : i<(f q b).length
    · rw [List.getElem?_append_left h] at p
      exact ⟨[],b,v,i,rfl,by simp [walk],p⟩
    rw [List.getElem?_append_right (by omega)] at p
    obtain ⟨l,t,u,j,g,e,f₁⟩ := ih p
    refine ⟨b::l,t,u,j,by rw [g];rfl,?_,f₁⟩
    rw [walk,List.length_append]
    omega

def pixel (a : Alphabet α) (c : Controller α) (g : Bool) (l : List (Sym α))
    (t : Sym α) (j : Nat) :=
  spot a (radius a c) (action a c g) zero l t (j+1)

def HighAt (a : Alphabet α) (c : Controller α) (m : Mode) (v : List (Sym α)) (i r : Nat) :=
  ∃ l t u j,v=l++t::u ∧ i=(image a c m l).length+j ∧
    (writeAt a c m (carry c false l) t)[j]?=some true ∧
    r=pixel a c m.broadcast l t j

theorem found (p : (image a c m v)[i]?=some true) : ∃r,HighAt a c m v i r := by
  obtain ⟨l,t,u,j,g,e,k⟩ := origin _ p
  exact ⟨_,l,t,u,j,g,e,k,rfl⟩

theorem reconstructed (d : Installed a c x z (s::v)) (h : Packed true w (s::v)) (j : s≠.junk)
    (p : (observed a c x z (s::v).length 1)[i]?=some true) :
    ∃r,HighAt a c (mode c w (s::v)) (s::v) i r := by
  simp only [observed,observe,time,show ¬(1:Nat)=0 by decide,↓reduceIte,
    firstImage (d.active 1) h j] at p
  exact found p

theorem selected (d : Installed a c x z (s::v)) (h : Packed true w (s::v)) (j : s≠.junk) :
    branchBit a c (run x (base a c (s::v).length 2)) z (s::v).length=
      (mode c w (s::v)).broadcast := by
  rw [branchBit,lateMode (d.active 2) h j]

variable {r : Nat}

theorem lit (d : Installed a c x z v) (p : HighAt a c m v i r) :
    let b := m.broadcast
    let f := (header a c b v).length+r
    let t := time a c v.length 1
    run x t (z-↑f+↑t)=true ∧
    Quad.Cut.Changed true zero (record a c b v) r (scan (action a c b) zero v) ∧
    r<(record a c b v).length := by
  obtain ⟨l,t,u,j,rfl,_,e,rfl⟩ := p
  have h : j+1<radius a c :=
    Nat.lt_of_le_of_lt (List.getElem?_eq_some_iff.mp e).choose
      (firstFits a c m ⟨carry c false l,false⟩ t)
  have k := visible a (radius a c) (action a c m.broadcast) zero l t u
    (prepared (d.active 1) m.broadcast) h
  rw [anchor] at k
  dsimp only
  refine ⟨?_,stripHit a _ _ zero l t u h,?_⟩
  · simp only [time,↓reduceIte,pixel,Int.natCast_add,←Int.sub_sub]
    exact k
  rw [record,total]
  exact lengthAt _ _ _ _ _ _ _ h

end Rule30.TrackSpool.Duo.Strike
