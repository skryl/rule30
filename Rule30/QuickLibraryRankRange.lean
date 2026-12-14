import Rule30.QuickLibraryRankControl

/-!
A specified, infinite sequence of successful comparisons on the
unchanged orbit reaches arbitrarily large distances. Both earlier
writes occur in every case and the two values have been read together.
-/
namespace Rule30.Quick.Seven.Library.Rank
open Braid Seal Courier

def round (k m : Nat) := (2*m+1)*2^(k+2)-1

variable {x y : Row} {j r : Int} {n : Nat} {p : Plan} {s : Keys}

theorem number (k m : Nat) : 2*round k m+2=(2*m+1)*2^(k+3) := by
  have pos := Nat.mul_pos (by omega : 0<2*m+1) (Nat.two_pow_pos (k+2))
  unfold round
  rw [Nat.pow_succ _ (k+2),←Nat.mul_assoc]
  omega

theorem form (k m : Nat) : ∃ v, round k m=2*v+1 := by
  have pos := Nat.mul_pos (by omega : 0<2*m+1) (Nat.two_pow_pos (k+1))
  refine ⟨(2*m+1)*2^(k+1)-1,?_⟩
  unfold round
  rw [Nat.pow_succ _ (k+1),←Nat.mul_assoc]
  omega

theorem Device.range (g : Device x j r n p s) (k m : Nat) :
    let y := launch x n (round k m)
    let v := marker x j (n+(k+3))
    v≤r-3-↑k ∧ Rightmost x y v ∧ First y j v := by
  obtain ⟨i,l,b,h⟩ := g.source
  subst x
  dsimp only [launch]
  rw [number,g.index]
  have d := descent g.aligned i l b g.large (k+3)
  exact ⟨by omega,hit g.aligned i l b g.large _ _⟩

theorem Device.keys (g : Device x j r n p s) (k m : Nat) :
    let h := round k m
    earlier x j r n p h=earlier x j r n p 3 ∧
    later x j r n p h=later x j r n p 3 := by
  intro h
  have z : Upper (r-1) x x := fun _ _ => rfl
  obtain ⟨lo,a,_⟩ := g.range k m
  have e := (g.first_key z h).mp (a.2 _ (by omega)).symm
  exact ⟨e,(g.second_key z h e).mp (a.2 _ (by omega)).symm⟩

theorem Loop.period (g : Loop x j r n p s) (m : Nat) :
    result (row x j r n (m+4)) r p=result (row x j r n m) r p := by
  unfold result
  rw [(g.issue (m+4)).2.1,(g.issue m).2.1,g.restore]

theorem Loop.repeat (g : Loop x j r n p s) (v : Nat) :
    earlier x j r n p (2*v+1)=earlier x j r n p 3 ∧
    later x j r n p (2*v+1)=later x j r n p 3 := by
  have inc (k : Nat) :
      earlier x j r n p (2*(k+1)+1)=earlier x j r n p (2*k+1) ∧
      later x j r n p (2*(k+1)+1)=later x j r n p (2*k+1) := by
    unfold earlier later
    rw [show 2*(2*(k+1)+1)=2*(2*k+1)+4 by omega,
      show 2*(2*k+1)+4+1=2*(2*k+1)+1+4 by omega,g.period,g.period]; simp
  induction v with
  | zero => exact ⟨(inc 0).1.symm,(inc 0).2.symm⟩
  | succ v ih => exact ⟨(inc v).1.trans ih.1,(inc v).2.trans ih.2⟩

theorem Loop.stable (g : Loop x j r n p s) (k m : Nat) :
    earlier x j r n p (round k m)=earlier x j r n p 3 ∧
    later x j r n p (round k m)=later x j r n p 3 := by
  obtain ⟨v,e⟩ := form k m
  rw [e]
  exact g.repeat v

theorem Device.precision (g : Device x j r n p s) (e : Upper (r-1) y x) (k m : Nat) :
    Upper (j+9-↑(n+(k+3):Nat)) (launch y n (round k m)) y := by
  have high : ∀ i>j+9, y i=plate i := by
    obtain ⟨i,l,b,h⟩ := g.source
    intro v hv
    have := g.endAt
    rw [e _ (by omega),h,(Courier.patch g.aligned i l b).high _ hv]
  have all (q : Nat) (u : Int) (hu : j+9-↑(n+(k+3):Nat)<u) :
      Courier.visit y (n+(k+3)) q u=y u := by
    unfold Courier.visit
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul,Nat.add_comm,Seal.hold high _ _ _ hu,ih]
  unfold launch
  rw [number,level]
  exact all _

end Rule30.Quick.Seven.Library.Rank
