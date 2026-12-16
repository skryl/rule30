import Rule30.DoubleRelayBobbinTrackQuietSpareRace

/-! No date is supplied to the listener. The first falling edge of
column zero tests an unbounded comparison. Its immediately preceding
sample distinguishes equality from strict inequality. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare.Race
open Watched.Control.Seven.Edge.Shore (stripe Fixed Gap)
set_option Elab.async false

def First (x : Row) (s : Nat) := fall x s ∧ ∀u<s,¬fall x u

variable {x : Row} {n m : Nat}

theorem Across.first (h : Across x n m) (p : 0<m) (l : n=m ∨ m+2≤n) :
    First x (2*m+1) ∧ run x (2*m) 0=decide (m<n) := by
  have g : run x (2*m) 0=decide (m<n) ∧ fall x (2*m+1) := by
    rcases l with rfl|q
    · rw [decide_eq_false (by omega)]
      exact h.equal p
    rw [decide_eq_true (by omega)]
    exact h.early q
  refine ⟨⟨g.2,fun u a f => ?_⟩,g.1⟩
  rcases (show u<2*m ∨ u=2*m by omega) with b|rfl
  · exact Bool.false_ne_true ((h.clear u (by omega) b).symm.trans f.1)
  exact Bool.false_ne_true (f.2.symm.trans g.2.1)

theorem Across.silent (h : Across x n m) (l : n<m ∨ n=m+1) : ¬seen x := by
  rintro ⟨s,u,v⟩
  rw [h.quiet l,decide_eq_true_eq] at u
  rw [h.quiet l,decide_eq_true (by omega)] at v
  contradiction

theorem Across.test (h : Across x n m) (p : 0<m) :
    seen x ↔ n=m ∨ m+2≤n := by
  constructor
  · intro u
    by_cases l : n<m ∨ n=m+1
    · exact False.elim (h.silent l u)
    omega
  intro l
  exact ⟨_,(h.first p l).1.1⟩

theorem absent (h : Fixed x (-2*↑n)) (g : ∀i : Int,-2*↑n<i → i≤2*↑n → x i=false) :
    ∀s,run x s 0=decide (2*n≤s) := by
  let y : Row := fun i => if i≤ -2*↑n then stripe i else decide (i=2*↑(n+2:Nat))
  have w : Across y n (n+2) := by
    refine ⟨by omega,fun i l => if_pos l,fun i a b => ?_,?_⟩
    · unfold y
      rw [if_neg (by omega),decide_eq_false (by omega)]
    unfold y
    rw [if_neg (by omega),decide_eq_true rfl]
  have e (t : Nat) (i : Int) (l : i+↑t≤2*↑n) : run x t i=run y t i := by
    apply light_cone
    intro j _ b
    by_cases d : j≤ -2*↑n
    · exact (h j d).trans (w.left j d).symm
    exact (g _ (by omega) (by omega)).trans (w.empty _ (by omega) (by omega)).symm
  intro s
  by_cases u : s≤2*n
  · rw [e _ _ (by omega),w.quiet (by omega),Nat.min_eq_left (by omega)]
  have d := w.advance (by omega) n (by omega) (by omega)
  rw [show -2*↑n+2*↑n=(0:Int) by omega] at d
  have b : Fixed (run x (2*n)) 0 := fun i l => (e _ _ (by omega)).trans (d.left _ l)
  rw [decide_eq_true (by omega),show s=2*n+(s-2*n) by omega,run_add]
  exact b.forever (by decide) _ _ (by decide)

def pair (u v : Nat) (z : Row) : Row := fun i =>
  if i≤ -2*↑(2*u+2:Nat) then stripe i else
  if i<2*↑(2*v+2:Nat) then false else if i=2*↑(2*v+2:Nat) then true else z i

theorem prepared (u v : Nat) (z : Row) : Across (pair u v z) (2*u+2) (2*v+2) := by
  refine ⟨by omega,fun i l => if_pos l,fun i a b => ?_,?_⟩
  · rw [pair,if_neg (by omega),if_pos b]
  rw [pair,if_neg (by omega),if_neg (by omega),if_pos rfl]

theorem compare (u v : Nat) (z : Row) : seen (pair u v z) ↔ v≤u := by
  rw [(prepared u v z).test (by omega)]
  omega

theorem read (u v : Nat) (z : Row) (h : v≤u) :
    First (pair u v z) (4*v+5) ∧ run (pair u v z) (4*v+4) 0=decide (v<u) := by
  rw [show 4*v+5=2*(2*v+2)+1 by omega,show 4*v+4=2*(2*v+2) by omega,
    show decide (v<u)=decide (2*v+2<2*u+2) by apply Bool.eq_iff_iff.mpr;simp]
  exact (prepared u v z).first (by omega) (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare.Race
