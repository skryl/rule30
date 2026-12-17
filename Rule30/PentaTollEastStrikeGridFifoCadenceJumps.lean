import Rule30.PentaTollEastStrikeGridFifoCadenceWave

/-! The path is nondecreasing. Every step advances by zero, one or
two cells. Inner changes on a single odd block are separated by
exactly eight ticks. Every other change is far from them. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Needle
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

def bump (q t : Nat) : Int :=
  if 8≤q ∧ q%2=1 ∧ base q= -28 ∧ 2^q+2≤t ∧ t<2^q+10 then 1 else 0

def move (t : Nat) := base t.log2+bump t.log2 t
def site (t : Nat) := move t+↑t
def trace (x : Row) := sample move x

def rightTime (t : Nat) :=
  ∃q : Nat,8≤q ∧ ((q%2=0 ∧ t=2^q) ∨ (q%2=1 ∧ (t=2^q+2 ∨ t=2^q+10)))

theorem near (t : Nat) : (t-1).log2=t.log2 ∨
    ∃r : Nat,t=2^(r+1) ∧ (t-1).log2=r ∧ t.log2=r+1 := by
  by_cases z : t≤1
  · left
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> simp [Nat.log2]
  let r := (t-1).log2
  have b : 2^r≤t-1 := Nat.log2_self_le (by omega)
  have u : t-1<2^(r+1) := Nat.lt_log2_self
  rcases (show t<2^(r+1) ∨ t=2^(r+1) by omega) with l|l
  · exact .inl (Nat.le_antisymm
      ((Nat.le_log2 (by omega : t≠0)).mpr (show 2^r≤t by omega))
      (Nat.le_of_lt_succ ((Nat.log2_lt (by omega : t≠0)).mpr l)))
  exact .inr ⟨r,l,rfl,by rw [l,Nat.log2_two_pow]⟩

theorem margin {q : Nat} (h : 8≤q) : 256≤2^q :=
  Nat.pow_le_pow_right (by decide : 0<2) h

theorem step (t : Nat) :
    move (t-1)-1≤move t ∧ move t≤move (t-1)+1 ∧ (jump move t → rightTime t) := by
  rcases near t with h|⟨r,a,h,b⟩
  · unfold jump move
    rw [h]
    unfold bump
    split <;> split <;> first
      | exact ⟨by omega,by omega,fun c => False.elim (c rfl)⟩
      | exact ⟨by omega,by omega,fun _ => ⟨t.log2,by omega,.inr ⟨by omega,by omega⟩⟩⟩
  have q : bump r (t-1)=0 := by
    rw [bump,if_neg]
    intro v
    have := margin v.1
    rw [Nat.pow_succ] at a
    omega
  have w : bump (r+1) t=0 := by rw [bump,if_neg (by omega)]
  have e := change r
  unfold jump move
  rw [h,b,q,w,Int.add_zero,Int.add_zero]
  refine ⟨e.1,e.2,?_⟩
  intro c
  have j : (r+1)%2=0 := by
    apply Classical.byContradiction
    intro y
    exact c (evenBase _ (by omega))
  have k : 8≤r+1 := by
    apply Classical.byContradiction
    intro y
    apply c
    rw [base,base,wave,wave,if_pos (by omega),if_pos (by omega)]
  exact ⟨r+1,k,.inl ⟨j,a⟩⟩

theorem speed (t : Nat) : site t≤site (t+1) ∧ site (t+1)≤site t+2 := by
  obtain ⟨a,b,_⟩ := step (t+1)
  rw [Nat.add_sub_cancel] at a b
  unfold site
  omega

theorem separated {p q : Nat} (h : 8≤p) (l : p<q) : 2^p+20<2^q := by
  have a := Nat.pow_le_pow_right (by decide : 0<2) (show p+1≤q from l)
  rw [Nat.pow_succ] at a
  have := margin h
  omega

theorem forced (x : Row) (t : Nat) (e : seen (trace x) t) : ∃q : Nat, t=2^q+1 := by
  obtain ⟨⟨u,a,b,p⟩,⟨v,c,d,r⟩⟩ := twice move x t e
  obtain ⟨i,f,h⟩ := (step u).2.2 p
  obtain ⟨j,g,l⟩ := (step v).2.2 r
  rcases Nat.lt_trichotomy i j with y|y|y
  · have := separated f y;omega
  · subst j
    exact ⟨i,by omega⟩
  have := separated g y
  omega

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Needle
