import Rule30.PentaPostPhases

/-! No bounded summary of an arbitrary stationary history can answer
all ray polarity queries. The obstruction already uses only time shifts
of one finite board. The query time may be arbitrarily late. -/
namespace Rule30.Penta.Post
set_option Elab.async false
open TrackOrigin (board)
variable (c : CTS.Program) (w : List Bool)

theorem separate {r i j : Nat} (l : i<j) (u : j≤2^r) (cut : Nat) :
    ∃ t, cut≤t ∧ ray (orbit c w i) (depth c w r) t ≠ ray (orbit c w j) (depth c w r) t := by
  apply Classical.byContradiction
  intro no
  have v : i+cut<j+cut := by omega
  apply phases c w v (r:=r) (by omega)
  intro t
  have e : cut≤(board c w).P*(cut+t) :=
    Nat.le_trans (Nat.le_add_right ..) (Nat.le_mul_of_pos_left _ ((board c w).e.positive _))
  have a : ray (orbit c w i) (depth c w r) ((board c w).P*(cut+t)) =
      ray (orbit c w j) (depth c w r) ((board c w).P*(cut+t)) :=
    Classical.byContradiction fun g => no ⟨_,e,g⟩
  rw [orbit_ray,orbit_ray,←Nat.add_assoc,←Nat.add_assoc] at a
  exact a

theorem collision {m r : Nat} (h : 2*m≤2^r) (code : Signal → Nat)
    (bound : ∀ q,code q<m) :
    let d := depth c w r
    ∃ x y, Clear x ∧ Bounded x ∧ Clear y ∧ Bounded y ∧
      code (trace x) = code (trace y) ∧ trace x d = trace y d ∧
      ∀cut,∃t, cut≤t ∧ polarity (trace x) d t ≠ polarity (trace y) d t := by
  let d := depth c w r
  let name (i : Nat) := trace (orbit c w i)
  have small (i : Nat) : 2*code (name i)+(name i d).toNat<2*m := by
    have a := bound (name i)
    have b := (name i d).toNat_le
    omega
  obtain ⟨i,j,l,u,b⟩ := Cascade.duplicate (2*m) _ small
  have matchName : code (name i) = code (name j) ∧ name i d = name j d := by
    cases e : name i d <;> cases f : name j d <;>
      simp only [e,f,Bool.toNat_true,Bool.toNat_false] at b <;> constructor <;> first | rfl | omega
  refine ⟨orbit c w i,orbit c w j,orbit_clear _ _ _,orbit_bounded _ _ _,orbit_clear _ _ _,
    orbit_bounded _ _ _,matchName.1,matchName.2,?_⟩
  intro cut
  obtain ⟨t,a,g⟩ := separate c w l (Nat.le_trans u h) cut
  refine ⟨t,a,?_⟩
  intro z
  apply g
  rw [←(carry (orbit_clear _ _ _) _).1,←(carry (orbit_clear _ _ _) _).1,pair_read,pair_read]
  change (name i d ^^ polarity _ _ _) = (name j d ^^ polarity _ _ _)
  rw [matchName.2,z]


theorem recent (k : Nat) :
    let d := depth c w (k+1)
    ∃ x y, Clear x ∧ Bounded x ∧ Clear y ∧ Bounded y ∧
      (∀n, n≤d → d≤n+k → trace x n=trace y n) ∧
      ∀cut,∃t, cut≤t ∧ polarity (trace x) d t ≠ polarity (trace y) d t := by
  let d := depth c w (k+1)
  let name (q : Signal) := Plan.Packed.pack (fun i => q (d-(i+1))) k
  have b : 2*(2^k)=2^(k+1) := by rw [Nat.pow_succ,Nat.mul_comm]
  obtain ⟨x,y,h,j,l,u,g,s,z⟩ :=
    collision c w (Nat.le_of_eq b) name (fun q => Plan.Packed.pack_lt ..)
  refine ⟨x,y,h,j,l,u,?_,z⟩
  intro n a f
  change n≤d at a
  change d≤n+k at f
  rcases Nat.eq_or_lt_of_le a with rfl|e
  · exact s
  have p := congrArg (fun v : Nat => v.testBit (d-n-1)) g
  dsimp only [name] at p
  rw [Plan.Packed.pack_bit,Plan.Packed.pack_bit,decide_eq_true (by omega : d-n-1<k),
    Bool.true_and,Bool.true_and,show d-(d-n-1+1)=n by omega] at p
  exact p

theorem unbounded (m : Nat) (code : Nat → Signal → Nat) (bound : ∀d q,code d q<m)
    (decode : Nat → Nat → Bool → Nat → Bool) :
    ¬∀x, Clear x → Bounded x → ∀d t, d≤t →
      decode d (code d (trace x)) (trace x d) t = polarity (trace x) d t := by
  intro h
  let r := 2*m
  let d := depth Observer.marker [] r
  have g : 2*m≤2^r := Nat.le_of_lt Nat.lt_two_pow_self
  obtain ⟨x,y,f,a,k,b,z,u,t⟩ := collision Observer.marker [] g (code d) (bound d)
  obtain ⟨j,e,l⟩ := t d
  apply l
  rw [←h x f a d j e,←h y k b d j e,z,u]

end Rule30.Penta.Post
