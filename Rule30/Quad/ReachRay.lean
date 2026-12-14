import Rule30.Quad.ReachStation

/-!
An outbound ray carries a single-site difference for every number
of ticks, with no further edits. To join such a ray to a path of
leftward tests, it suffices to reach four adjacent right-moving
coordinates. Three single-tick tests suffice between the straight
segments. These tests start from the ordinary orbit.
-/
namespace Rule30.Quad.Reach

abbrev empty : Row := fun _ => false
def Top (x : Row) (r : Int) := Rightmost x empty r

variable {x : Row} {r a b k : Int} {s t u n : Nat}

theorem Top.after (f : Top x r) (s : Nat) : Top (run x s) (r+↑s) := by
  have z : run empty s=empty := by
    induction s with
    | zero => rfl
    | succ s ih => rw [run,ih];rfl
  unfold Top at *
  simpa only [z] using f.after s

private theorem constant (x : Row) (k : Int) (n : Nat)
    (h : ∀ i≤n+1, run x i (k+↑i)=x k) : x (k+↑(n+1))=false := by
  have z (i : Nat) (hi : i≤n) : run x i (k+1+↑i)=false := by
    have e := h (i+1) (by omega)
    rw [run,step,show k+↑(i+1)-1=k+↑i by omega,h i (by omega),localRule,
      show k+↑(i+1)=k+1+↑i by omega] at e
    cases v : run x i (k+1+↑i) <;> cases h' : x k <;> simp_all
  induction n generalizing k with
  | zero => simpa [run] using z 0 (by decide)
  | succ n ih =>
    rw [show k+↑(n+1+1)=k+1+↑(n+1) by omega]
    apply ih (k+1)
    · intro i hi
      rw [z _ hi]
      simpa [run] using (z 0 (by omega)).symm
    intro i hi
    have e := z (i+1) (by omega)
    rw [run,step,localRule,show k+1+↑(i+1)-1=k+1+↑i by omega,z _ (by omega),
      show k+1+↑(i+1)=k+1+1+↑i by omega] at e
    simpa using (Bool.or_eq_false_iff.mp (by simpa using e)).1

/-- Every ray strictly behind the rightmost one has zeros with bounded gaps. -/
theorem Top.low (f : Top x r) (below : k<r) (s : Nat) :
    ∃ v, s≤v ∧ v≤s+(r-k).toNat ∧ run x v (k+↑v)=false := by
  let n := (r-k-1).toNat
  apply Classical.byContradiction
  intro miss
  have h (i : Nat) (hi : i≤n+1) : run (run x s) i (k+↑s+↑i)=true := by
    rw [←run_add,show k+↑s+↑i=k+↑(s+i) by omega]
    cases z : run x (s+i) (k+↑(s+i)) with
    | true => rfl
    | false => exact False.elim (miss ⟨s+i,by omega,by unfold n at hi;omega,z⟩)
  have e := constant (run x s) (k+↑s) n
    (fun i hi => (h i hi).trans (by simpa [run] using (h 0 (by omega)).symm))
  rw [show k+↑s+↑(n+1)=r+↑s by unfold n;omega] at e
  exact (f.after s).1 e

/-- Direct, uninterrupted propagation on a straight rightward ray. -/
theorem straight (x : Row) (s : Nat) (a : Int) (endTime : s≤t) :
    Rightmost (run (flip (run x s) a) (t-s)) (run x t) (a+↑t-↑s) := by
  have d : Rightmost (flip (run x s) a) (run x s) a := by
    refine ⟨(single _ _ _).mpr rfl,?_⟩
    intro j hj
    rw [flip,if_neg (by omega)]
  have e := d.after (t-s)
  rwa [←run_add,Nat.add_sub_of_le endTime,show a+↑(t-s)=a+↑t-↑s by omega] at e

theorem vertical (low : run x s (a+1)=false) : Link x s a (s+1) a := by
  refine ⟨by omega,by omega,Or.inl rfl,?_⟩
  rw [show s+1-s=1 by omega,run,run,run,step,step]
  simp [flip,localRule,low,show a-1≠a by omega,show a+1≠a by omega]

/-- A route made of straight rays, with exactly n single-tick vertical
comparisons between them. The rays and links all use the original row. -/
inductive Outward (x : Row) (s : Nat) (a : Int) : Nat → Nat → Int → Prop
  | ray {t} : s≤t → Outward x s a 0 t (a+↑t-↑s)
  | cross {n t b u} : Outward x s a n t b → Link x t b (t+1) b →
      t+1≤u → Outward x s a (n+1) u (b+↑u-↑(t+1))

def width (r k : Int) := (r-k).toNat+2

theorem spread (f : Top x r) (behind : k+1<r) (n : Nat) (small : n≤3)
    (late : s+n*width r k≤t) :
    Outward x s (k+↑s) n t (k+↑t-↑n) := by
  induction n generalizing t with
  | zero =>
    rw [show k+↑t-↑(0:Nat)=k+↑s+↑t-↑s by omega]
    exact .ray (by omega)
  | succ n ih =>
    have less : k-↑n+1<r := by omega
    obtain ⟨v,beginning,last,low⟩ := f.low less (s+n*width r k)
    have p := ih (t:=v) (by omega) beginning
    rw [show k-↑n+1+↑v=k+↑v-↑n+1 by omega] at low
    rw [show k+↑t-↑(n+1)=k+↑v-↑n+↑t-↑(v+1) by omega]
    refine .cross p (vertical low) ?_
    rw [Nat.succ_mul] at late
    unfold width at *
    omega

end Rule30.Quad.Reach
