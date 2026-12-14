import Rule30.Crossing.Encounter

/-!
Compatibility of all finite programs gives one infinite initial row.
Its program advances by 118 cells in 78 ticks in front coordinates.
All proofs below refer to a single autonomous trajectory.
-/
namespace Rule30.PhaseReader.Memory.Route.Connect
open MovingCounter Packet Plan.Packed Routing

private theorem longer (o : Op) (y : Row) {m n : Nat} (le : n ≤ m) :
    Op.Pins (o.fill y m) (o.width+n) (o.fill y n) := by
  intro i lo hi
  induction m with
  | zero =>
    have z : n=0 := by omega
    subst n
    rfl
  | succ m prev =>
    by_cases eq : m+1=n
    · rw [eq]
    rw [Op.fill]
    dsimp only
    rw [if_neg (by omega)]
    exact prev (by omega)

private theorem congruent (o : Op) {y z : Row} {n : Nat} (h : Op.Pins y n z) :
    o.fill y n = o.fill z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih (fun i lo hi => h _ (by omega) hi)
    funext i
    rw [Op.fill,Op.fill]
    simp only [e,h _ (show -(↑(n+1):Int) ≤ -(n:Int)-1 by omega) (by omega)]

private theorem across (o : Op) {y z : Row} {m n : Nat}
    (le : n ≤ m) (h : Op.Pins y n z) :
    Op.Pins (o.fill y m) (o.width+n) (o.fill z n) := by
  rw [← congruent o h]
  exact longer o y le

theorem nested {m n : Nat} (le : n ≤ m) : Op.Pins (program m) (118*n) (program n) := by
  induction n generalizing m with
  | zero => intro i lo hi;omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [program,program,show 118*(n+1)=scan.width+(40+118*n) by change _=78+_;omega]
      apply across scan (by omega)
      exact across link (m:=118*m) (n:=118*n) (by omega) (ih (by omega))

theorem extension (u v : Bool) {m n : Nat} (le : n ≤ m) (i : Int)
    (lo : -118*(↑n+1) ≤ i) : initial m u v i = initial n u v i := by
  by_cases h : -78 ≤ i
  · rw [initial,initial,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have e := across loader (m:=40+118*m) (n:=40+118*n)
    (y:=fun j => program (m+1) (j-78)) (z:=fun j => program (n+1) (j-78)) (by omega)
    (fun j low neg => nested (by omega) _ (by omega) (by omega))
  rw [initial,initial,if_neg (by omega),if_pos (by omega),if_neg (by omega),if_pos (by omega)]
  exact e _ (by change -(↑(95+(40+118*n):Nat):Int) ≤ i-17;omega) (by omega)

/-- Each requested initial cell requires only a finite calculation. -/
def endless (u v : Bool) : Row := fun i => initial (-i).toNat u v i

theorem agrees (u v : Bool) (n : Nat) (i : Int) (lo : -118*(↑n+1) ≤ i) :
    endless u v i = initial n u v i := by
  unfold endless
  by_cases e : n ≤ (-i).toNat
  · exact extension u v e _ lo
  exact (extension u v (m:=n) (n:=(-i).toNat) (by omega) i (by omega)).symm

theorem inputs (u v : Bool) :
    endless u v 17 = u ∧ endless u v 18 = v ∧
    ∀ i : Int, i ≠ 17 → i ≠ 18 → endless u v i = endless false false i := by
  refine ⟨(direct _ u v).1,(direct _ u v).2.1,fun i hi hj => (direct _ u v).2.2 i hi hj⟩

theorem right (u v : Bool) (i : Int) (gt : 37 < i) : endless u v i = false :=
  blank _ u v i (Or.inr gt)

theorem arbitrary (u v : Bool) (n : Nat) :
    Ready (front (endless u v) 11) (n+1) (Branch.selector u v) := by
  have h := loaded n u v
  have eq (i : Int) (hi : -118*(↑n+1) ≤ i) :
      front (endless u v) 11 i = front (initial n u v) 11 i := by
    apply light_cone
    intro j lo _
    exact agrees _ _ _ _ (by omega)
  constructor
  · intro i lo hi
    rw [eq _ (by omega)]
    exact h.1 _ lo hi
  · intro i hi
    rw [eq _ (by omega)]
    exact h.2 _ hi

theorem all_stages (u v : Bool) (k n : Nat) :
    Ready (view (endless u v) k) (n+1) (Branch.selector u v) := by
  induction k generalizing n with
  | zero =>
    have eq (x : Row) : view x 0 = front x 11 := by funext i; simp [view,atSite]
    rw [eq]
    exact arbitrary u v n
  | succ k ih =>
    rw [view_next]
    exact (ih (n+1)).next

theorem forever (u v : Bool) (k : Nat) :
    let s := Branch.selector u v
    run (endless u v) (tick k s) (site k s) = s := by
  intro s
  have p := (all_stages u v k 0).output
  rwa [selected_site,atSite,Int.add_zero] at p

theorem causal (u v : Bool) (k : Nat) :
    let s := Branch.selector u v
    let t := tick k s
    let j := site k s
    let flipped := edit (run (endless u v) t) j (!s)
    run flipped 78 (j-40) = !s :=
  (all_stages u v k 1).flipped

/-- The entire crossing series on one input, for every stage. -/
theorem recurring (u v : Bool) (k : Nat) :
    let x := endless u v
    let s := Branch.selector u v
    let t := meeting k s
    let j := ray k
    front x (base k) (j+78) = s ∧
    (∀ a : Nat, a ≤ 2+s.toNat →
      front x (base k+(16*a+4)) j = mode true false (a+1)) ∧
    (∀ a : Nat, 16*a < 48+delay s → front x (base k+16*a) (j+6) = false) ∧
    front x t (j+6) = true ∧ front x t j = s ∧ front x (t+4) j = s :=
  (all_stages u v k 0).effects

theorem recurrence (u v : Bool) (i : Int) (neg : i < 0) :
    front (endless u v) 89 (-118+i) = front (endless u v) 11 i := by
  let n := (-i).toNat
  have b : -(↑(118*(n+1):Nat):Int) ≤ i := by unfold n;omega
  have s := (all_stages u v 1 n).1 i b neg
  have q := (arbitrary u v n).1 i b neg
  have eq := s.trans q.symm
  rw [view,atSite,show -(118:Int)*↑(1:Nat)= -118 by decide] at eq
  exact eq

end Rule30.PhaseReader.Memory.Route.Connect
