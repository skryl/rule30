import Rule30.PentaTollSwiftWakeReachReset

/-!
A single raw slot of the marker-only orbit retains the entire
period of the prefix ending at that slot. There are no drops in
least period between consecutive digit positions, even when only
an odd grid of stations is inspected. All observations here are on
one unmodified trajectory.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Reach
open Batch (Digits offset)
set_option Elab.async false
set_option maxHeartbeats 2100000

variable {n t i d : Nat} {r : Nat → Int}

private theorem twice (h : Digits (row []) r) (q : Quiet (row []) 0 t n)
    (l : offset r i≤n) (a : 2^(i+1) ∣ t) : 2^(i+2) ∣ t := by
  obtain ⟨m,e⟩ := a
  by_cases v : m%2=0
  · refine ⟨m/2,?_⟩
    rw [Nat.pow_succ 2 (i+1),Nat.mul_assoc,show 2*(m/2)=m by omega,e]
  have g := Wake.odd (h.1 (i+1)) (m/2)
  rw [show 2*(m/2)+1=m by omega,Nat.one_mul,Nat.mul_comm,←e] at g
  exact False.elim (g.1 ((q.reset (mark [])) _ (by have := h.position i;omega)))

theorem multiple (h : Digits (row []) r) (q : Quiet (row []) 0 t n)
    (l : offset r i≤n) : 2^(i+2) ∣ t := by
  induction i with
  | zero =>
    have g := q.interval 1 (by omega) (by omega)
    have v := clock (mark []) t
    rw [phase,Int.add_comm] at v
    rw [Ruler.frame,v,decide_eq_false_iff_not] at g
    exact twice h q l ⟨t/2,by rw [show 2^(0+1)=2 by decide];omega⟩
  | succ i ih =>
    exact twice h q l (ih (Nat.le_trans (Nat.le_of_lt (h.ordered (Nat.lt_succ_self i))) l))

theorem cycle (h : Digits (row []) r) (l : offset r i≤n) (u : n<offset r (i+1)) :
    Quiet (row []) 0 t n ↔ 2^(i+2) ∣ t := by
  refine ⟨fun q => multiple h q l,?_⟩
  rintro ⟨m,rfl⟩
  apply Reset.quiet
  intro j b
  have f := h.1.right (i+2) 0 m (j:=j) (by have z : -(↑(offset r (i+1)):Int)=r (i+2) := h.position (i+1);omega)
  rwa [Nat.zero_add,Nat.one_mul,Ruler.origin] at f

theorem exactPeriod (h : Digits (row []) r) (l : offset r i≤n) (u : n<offset r (i+1))
    (o : d%2=1) (p lo : Nat) :
    (∀ m,lo≤m → read (row []) (d*(m+p)) n=read (row []) (d*m) n) ↔ 2^(i+2) ∣ p := by
  constructor
  · intro e
    have a : Quiet (row []) 0 0 n := by simpa using recurring n 0
    apply (cycle h l u).mp
    intro v b
    rw [Int.zero_sub,Nat.add_comm p,
      allPhases (mark []) o p lo (k:=n) (fun m z _ => e m z) v]
    have g := a v b
    rwa [Nat.zero_add,Int.zero_sub] at g
  rintro ⟨q,rfl⟩ m _
  have f := h.1.right (i+2) (d*m+n) (d*q) (j:= -↑n)
    (by have z : -(↑(offset r (i+1)):Int)=r (i+2) := h.position (i+1);omega)
  rw [frame,frame,Nat.mul_add,Nat.mul_left_comm d (2^(i+2)),
    show d*m+2^(i+2)*(d*q)+n=d*m+n+2^(i+2)*(d*q) by omega]
  rwa [Nat.one_mul] at f

theorem noDrop (h : Digits (row []) r) (l : offset r i≤n) {p : Nat}
    (a : 0<p) (b : p<2^(i+2)) :
    ∃ u,u<gap n ∧ Ruler.frame (row []) u (-↑n)=false ∧
      Ruler.frame (row []) (p+u) (-↑n)=true := by
  apply Classical.byContradiction
  intro no
  have start : Quiet (row []) 0 0 n := by simpa using recurring n 0
  have q : Quiet (row []) 0 p n := by
    intro u v
    rw [Int.zero_sub]
    have f := start u v
    rw [Int.zero_sub,Nat.zero_add] at f
    cases g : Ruler.frame (row []) (p+u) (-↑n)
    · rfl
    exact False.elim (no ⟨u,v,f,g⟩)
  exact Nat.not_le_of_gt b (Nat.le_of_dvd a (multiple h q l))

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Reach
