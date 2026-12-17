import Rule30.PentaTollSwiftWakeScanInput

/-!
An isolated change at an arbitrary slot and date affects every
sufficiently late epoch of the same detector. Earlier epochs too
narrow to include the changed ray stay quiet. Even arbitrary extra
changes west of the indicated cell do not alter these conclusions.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Scan
set_option Elab.async false
set_option maxHeartbeats 2000000

def heard (y : Row) (s t : Nat) := run y (t-s) (watch t)=true

variable {y : Row} {k s t e : Nat}

theorem covered (a : first k≤e) : 3≤e ∧ k≤4*radius e := by
  unfold first at a
  unfold radius
  omega

theorem location (v : Rightmost y (run (row []) s) (↑s-↑k)) (l : s≤t) :
    Rightmost (run y (t-s)) (run (row []) t) (↑t-↑k) := by
  have f := v.after (t-s)
  rwa [←run_add,Nat.add_sub_of_le l,show (↑s:Int)-↑k+↑(t-s:Nat)=↑t-↑k by omega] at f

theorem inside (v : Rightmost y (run (row []) s) (↑s-↑k))
    (l : s≤start e) (a : first k≤e) :
    run y (start e-s) (↑(start e)-↑k)=true := by
  obtain ⟨b,r⟩ := covered a
  have g := (location v l).1
  have low := reset (mark []) b (-↑k) (by omega)
  rw [Reach.zeroPrefix _ (by omega),show -(↑k:Int)+↑(start e)=↑(start e)-↑k by omega] at low
  rw [low] at g
  exact (show ∀ x : Bool,x≠false → x=true by decide) _ g

theorem reports (v : Rightmost y (run (row []) s) (↑s-↑k))
    (l : s≤start e) (a : first k≤e) :
    ∃ u,u<duration e ∧ heard y s (start e+u) := by
  obtain ⟨b,r⟩ := covered a
  have nonempty : ¬Block (run y (start e-s)) (site e) (2*radius e) := by
    intro q
    have d := q (↑(start e)-↑k) (by unfold site;omega) (by unfold site;omega)
    rw [inside v l a] at d
    contradiction
  obtain ⟨u,p,g⟩ := report nonempty
  refine ⟨u,p,?_⟩
  rw [heard,alternating b p,show start e+u-s=start e-s+u by omega,run_add]
  exact g

theorem outside (k t : Nat) (a : t<start (first k)) : (↑t:Int)-↑k<watch t := by
  unfold watch
  dsimp only
  split
  next v =>
    have z : t≠0 := by have := Nat.log2_le_self t;omega
    have g : t.log2<first k := (Nat.log2_lt z).mpr a
    have b : start t.log2≤t := Nat.log2_self_le z
    have p := v.2
    unfold first at g
    unfold duration radius at p
    unfold site radius
    omega
  omega

theorem early (v : Rightmost y (run (row []) s) (↑s-↑k))
    (l : s≤t) (a : t<start (first k)) : ¬heard y s t := by
  intro g
  rw [heard,(location v l).2 _ (outside k t a)] at g
  exact dark _ g

theorem direct (v : Rightmost y (run (row []) s) (↑s-↑k))
    (l : s≤start e) (a : first k≤e) (r : 2*radius e≤k) (p : k%2=0) :
    heard y s (start e+(k-2*radius e)) := by
  obtain ⟨b,u⟩ := covered a
  let i := k-2*radius e
  have eq : watch (start e+i)=(↑(start e+i:Nat):Int)-↑k := by
    rw [alternating b (by unfold duration i;omega),site]
    unfold i
    omega
  have f := (location v (t:=start e+i) (by omega)).1
  rw [←eq] at f
  have old : run (row []) (start e+i) (watch (start e+i))=false :=
    (show ∀ x : Bool,¬x=true → x=false by decide) _ (dark _)
  rw [old] at f
  exact (show ∀ x : Bool,x≠false → x=true by decide) _ f

theorem isolated (s k : Nat) :
    let y := flip (run (row []) s) (↑s-↑k)
    (∀ t,s≤t → t<start (first k) → ¬heard y s t) ∧
    ∀ e,s≤start e → first k≤e → ∃ u,u<duration e ∧ heard y s (start e+u) := by
  have g := Stream.single (run (row []) s) (↑s-↑k)
  have v : Rightmost (flip (run (row []) s) (↑s-↑k)) (run (row []) s) (↑s-↑k) :=
    ⟨g.1,fun i l => g.2 i (by omega)⟩
  exact ⟨fun _ l a => early v l a,fun _ l a => reports v l a⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Scan
