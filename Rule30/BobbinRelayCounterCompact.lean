import Rule30.BobbinRelayCounterDelay
import Rule30.TwoReachPoolCount

/-!
Specialize only to the instruction table. A surviving path has at
most four operand comparisons after replacing repeated checks by
their extrema. This preserves the acceptance test for either carried
bit, not just the bit arising on an ordinary computation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Counter.Compact
open Two
open Two.Paths (Path Place Atom beginAt history read)
open Two.Ray (Table Label State)
open Two.Reach
open HiddenTile.Holly
open HiddenTile.Holly.Home.Serial (Codebook)
set_option Elab.async false

variable {m j : Nat} {p : Table m} {s : State m} {q : Label m} {d : Proposal m}
  {a : Place m} {w : Path m} {b : Bool}

def allowed (p : Table m) (q : Label m) (w : Path m) :=
  (trial q w).strip.all (Pool.tableOnly p)
def paths (p : Table m) (q : Label m) (j : Nat) :=
  (proposals q j).filter (allowed p q)
def reduce (d : Proposal m) : Proposal m :=
  { d with strip := (Pool.bounds true d.strip ++ Pool.bounds false d.strip).filter (fun a => decide (a≠.one)) }
def apply (p : Table m) (q : Label m) (v : Atom m → Bool) (j : Nat) : Codebook :=
  (paths p q j).flatMap fun w => block v (reduce (trial q w))

theorem entries (p : Table m) (a : Place m) (w : Path m) :
    (build a w).strip.all (Pool.tableOnly p)=(Pool.tests a w).all (Pool.tableOnly p) := by
  induction w generalizing a with
  | nil => rfl
  | cons e w ih =>
    rcases w with _|⟨u,_|⟨k,w⟩⟩
    · rfl
    · have g : Pool.tableOnly p (Paths.flag a e.1)=true := by cases e.1 <;> rfl
      simp only [build,Pool.tests,List.all_cons,g,Bool.true_and]
      rfl
    rw [build,Pool.tests,List.all_cons,List.all_cons,ih];rfl

theorem four (d : Proposal m) : (reduce d).strip.length≤4 := by
  refine Nat.le_trans (List.length_filter_le ..) ?_
  simp [Pool.bounds]

theorem constants (p : Table m) (x y : Nat) (u : List (Atom m)) :
    (u.filter (fun a => decide (a≠.one))).all (read p x y)=u.all (read p x y) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    by_cases e : a=.one
    · subst a
      rw [List.filter_cons,if_neg (by simp),ih,List.all_cons];rfl
    rw [List.filter_cons,if_pos (decide_eq_true e),List.all_cons,List.all_cons,ih]

theorem accepts (v : allowed p q w=true) (x y : Nat) :
    OK (read p x y) b (reduce (trial q w)) ↔ OK (read p x y) b (trial q w) := by
  unfold allowed at v
  rw [OK,OK,reduce]
  simp only [constants,List.all_append,Pool.bounds_ok]
  simp only [Pool.split_tests,v,Bool.true_and]
  rfl

theorem full (p : Table m) (s : State m) (j : Nat) :
    history p s (j+1)∈paths p s.pc j := by
  rw [paths,List.mem_filter,allowed,trial,entries]
  have v := (Pool.start_trace p s (history p s (j+1))).mpr (by rw [Paths.history_length])
  rw [Pool.split_tests,Bool.and_eq_true,Bool.and_eq_true] at v
  exact ⟨Pool.member_history p s _,v.1.1⟩

theorem small (p : Table m) (q : Label m) (j : Nat) :
    (paths p q j).length≤(j+2)*(j+3)/2 := by
  let u := (Pool.triangle (j+1)).map (fun r => history p ⟨q,r.1,r.2⟩ (j+1))
  have z : u.length=(j+2)*(j+3)/2 := by simp only [u,List.length_map,Pool.area]
  rw [←z]
  apply Pool.length_le (List.Pairwise.filter _ (Pool.distinct q (j+1)))
  intro w h
  obtain ⟨r,v⟩ := List.mem_filter.mp h
  rw [allowed,trial,entries] at v
  obtain ⟨l,e⟩ := Pool.sound r
  obtain ⟨t,x,y,g⟩ := (Pool.feasible_iff _ _).mp e
  rw [Pool.split_tests] at g
  have a : (Pool.tests (beginAt q) w).all (read p x y)=true := by
    rw [Pool.split_tests,v]
    simp_all
  have c := (Pool.start_trace p ⟨q,x,y⟩ w).mp a
  rw [l] at c
  obtain ⟨b,d,y',r⟩ := Pool.footprint p ⟨q,x,y⟩ (j+1)
  refine List.mem_map.mpr ⟨(min x b,min y d),Pool.triangle_mem (by omega),?_⟩
  exact (r _ _ (by simp) (by simp)).trans c.symm

theorem effect (p : Table m) (s : State m) (j : Nat) (b : Bool) :
    eval (apply p s.pc (readout p s) j) (ready b)=
      eval (scan s.pc (readout p s) (proposals s.pc j)) (ready b) := by
  let v := readout p s
  let c (w : Path m) := block v (reduce (trial s.pc w))
  have stable' (ws : List (Path m)) (r : Result) : eval (ws.flatMap c) (won r)=won r := by
    induction ws with
    | nil => rfl
    | cons w ws ih => rw [List.flatMap_cons,join,(preserved v _ r).2,ih]
  suffices ∀ ws : List (Path m),
      eval ((ws.filter (allowed p s.pc)).flatMap c) (ready b)=eval (scan s.pc v ws) (ready b)
      from this _
  intro ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have g : scan s.pc v (w::ws)=block v (trial s.pc w)++scan s.pc v ws := rfl
    rw [g,join,result,List.filter_cons]
    split
    next a =>
      rw [List.flatMap_cons,join]
      unfold c
      rw [result]
      have e := accepts (b:=b) a s.x s.y
      change OK v b _ ↔ OK v b _ at e
      by_cases u : OK v b (trial s.pc w)
      · rw [if_pos u,if_pos (e.mpr u)]
        exact (stable' _ _).trans (stable s.pc v ws (trial s.pc w).out).symm
      rw [if_neg u,if_neg (fun l => u (e.mp l))]
      exact ih
    next a =>
      have e : ¬OK v b (trial s.pc w) := by
        intro l
        have z := l.2
        rw [show v=read p s.x s.y from rfl,Pool.split_tests,Bool.and_eq_true,
          Bool.and_eq_true] at z
        exact a z.1.1
      rw [if_neg e]
      exact ih

end Rule30.ForwardLoom.Bobbin.Relay.Counter.Compact
