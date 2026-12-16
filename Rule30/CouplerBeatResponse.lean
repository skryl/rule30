import Rule30.CouplerBeatTurn

/-! Finite warnings from the growing eastern region. Once the two
travel delays have elapsed, the response bound has the exact coefficient
25 at detector sites. -/
namespace Rule30.Coupler.Beat
open Center.Reverse (word short crop)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y : Row} {a b p i : Int} {n k m t : Nat}

theorem region (h : Ready x a) (g : Through x a (5*m+(n+4)))
    (d : i≤east a m+1) (l : t<8*(n+4)) :
    run x (15*m+t) i=clock a (15*m+t) i := by
  obtain ⟨u,v⟩ := extension h g
  rw [run_add,Reach.left u v l _ d,clock,clock]
  exact same (by unfold east;omega)

theorem interior (h : Ready x a) (g : Through x a (5*m+(n+4)))
    (d : i≤east a m-1) (l : t<8*(n+5)) :
    run x (15*m+t) i=clock a (15*m+t) i := by
  obtain ⟨u,v⟩ := extension h g
  rw [run_add,wait u v l d,clock,clock]
  exact same (by unfold east;omega)

theorem speed (h : Ready x a) (w : 15*m≤t) (d : i≤east a m+1)
    (e : run x t i≠clock a t i) :
    ∃s,s≤max (40*m+32) (t+25*m+(if i≤east a m-1 then 0 else 8)) ∧
      FirstPair x (a-1) s := by
  let add : Nat := if i≤east a m-1 then 0 else 1
  let n := ((t-15*m)/8+add)-4
  have q : ∃j,j<5*m+(n+4) ∧ Low x a j := by
    apply Classical.byContradiction
    intro y
    have g : Through x a (5*m+(n+4)) := fun j l v => y ⟨j,l,v⟩
    apply e
    rw [←Nat.add_sub_of_le w]
    by_cases z : i≤east a m-1
    · exact interior h g z (by unfold n add;rw [if_pos z];omega)
    exact region h g d (by unfold n add;rw [if_neg z];omega)
  obtain ⟨j,l,v⟩ := q
  obtain ⟨k,u,f⟩ := earlier v
  refine ⟨_,?_,timed h f⟩
  unfold n add at l
  split <;> rename_i z
  · rw [if_pos z] at l;omega
  rw [if_neg z] at l;omega

theorem prompt (h : Ready x a) (w : 15*m+32≤t)
    (e : run x t (east a m-1)≠clock a t (east a m-1)) :
    ∃s,s≤t+25*m ∧ FirstPair x (a-1) s := by
  obtain ⟨j,l,d⟩ := speed h (m:=m) (by omega) (by omega) e
  rw [if_pos (by omega)] at l
  exact ⟨_,by omega,d⟩

/-- The first deviation at one eastern detector after the alignment time. -/
def Break (x : Row) (a : Int) (m t : Nat) :=
  15*m≤t ∧ run x t (east a m-1)≠clock a t (east a m-1) ∧
    ∀s,15*m≤s → s<t → run x s (east a m-1)=clock a s (east a m-1)

theorem upstream (h : Ready x a) (g : FirstLow x a k) (l : 5*m+4≤k) :
    Break x a m (8*(k+1)-25*m) ∧ Pair x (east a m-1) (8*(k+1)-25*m) := by
  obtain ⟨v,b⟩ := lateTurn h g l
  let u := 8*(k-5*m+1)
  have p : 0<u := by unfold u;omega
  have d : 8*(k+1)-25*m=15*m+u := by unfold u;omega
  have q : Pair x (east a m-1) (15*m+u) :=
    (shiftPair _ _ _ p).mp (timed v b).1
  rw [d]
  refine ⟨⟨by omega,?_,?_⟩,q⟩
  · intro e
    have r := q.2.2
    rw [e,clock,same (p:=-1) (by unfold u east;omega)] at r
    exact (by decide +kernel : bit (-1)≠false) r
  intro s w f
  have r := wait v b.2 (t:=s-15*m) (by unfold u at f;omega)
    (i:=east a m-1) (by omega)
  rw [←run_add,Nat.add_sub_of_le w] at r
  rw [r,clock,clock]
  exact same (by unfold east;omega)

theorem transit (h : Ready x a) (g : Through x a (5*m+4)) (l : 15*m≤t) :
    Break x a m t ↔ FirstPair x (a-1) (t+25*m) := by
  constructor
  · rintro ⟨w,e,u⟩
    obtain ⟨j,_,r⟩ := speed h w (by omega : east a m-1≤east a m+1) e
    obtain ⟨k,d,f⟩ := (exactTime h).mp r
    have p : 5*m+4≤k := Nat.le_of_not_gt (fun v => g _ v d.1)
    obtain ⟨q,_⟩ := upstream h d p
    have a₁ := Nat.le_of_not_gt (fun s => q.2.1 (u _ q.1 s))
    have a₂ := Nat.le_of_not_gt (fun s => e (q.2.2 _ w s))
    rwa [show t+25*m=j by omega]
  intro r
  obtain ⟨k,d,f⟩ := (exactTime h).mp r
  have p : 5*m+4≤k := Nat.le_of_not_gt (fun v => g _ v d.1)
  have q := (upstream h d p).1
  rwa [show 8*(k+1)-25*m=t by omega] at q

end Rule30.Coupler.Beat
