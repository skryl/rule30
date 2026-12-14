import Rule30.ForwardBorrowRepeat

/-!
Two independent diagnostic tests. The first changes either loaded
cell and the second changes either intermediate cell. Each comparison
starts at its own observation on an ordinary sweep. No replacement is
made on the unmodified trajectory.
-/
namespace Rule30.Twin.Dual.Borrow
open RingScan
open Storage (Script toggle select)

def compare (x : Tape) (n m i d : Nat) (r : Pair) :=
  atTime (write (frame x n i d) (port i) r) (stamp m i-(stamp n i+d))

variable {n m i j d : Nat} {x y : Tape} {s : Bool} {e r : Pair}

theorem Repeat.agree (h : Repeat x (port i) s e r) (a : ∀ j<port i+54,y j=x j) :
    Repeat y (port i) s e r :=
  ⟨(read_eq a).trans h.data,(a _ (by omega)).trans h.flag,(a _ (by omega)).trans h.sent⟩

theorem unchanged_run (x : Tape) (a : n<m) (b : i≤n) (u : d≤6) :
    compare x n m i d (read (frame x n i d) (port i))=frame x m i 0 := by
  have v := chronology a b (show i≤m by omega)
  rw [compare,unchanged,frame,following,Nat.add_sub_of_le (by omega)];rfl

theorem computed (x : Tape) (a : n<m) (b : i≤n) (u : d≤6) (r : Pair) (c : j<width n) :
    compare x n m i d r j=
      passes (write (passes (stage x i) (6-d)) (port i) r) d j := by
  rw [compare,elapsed _ a b u c]
  refine Loop.prefix_equal (n:=width n) ?_ _ _ c
  intro k t
  simp [write,replace,sampled x b u t]

theorem protected_rays (x : Tape) (i : Nat) (e : Pair) (t : Nat) (a : j<port i) :
    atTime (write x (port i) e) t j=atTime x t j := by
  rw [run_eq,run_eq]
  exact local_steps _ _ (fun k _ _ => outside x (port i) e k (by omega) (by omega))

theorem restored (x : Tape) (a : n<m) (b : i≤n) (u : d≤6) (r : Pair) (c : j<width n) :
    atTime (compare x n m i d r) d j=write (frame x n i d) (port i) r j := by
  let v := write (frame x n i d) (port i) r
  have z : steps (passes v d) d j=v j := congrFun (cancel _ _) j
  rw [run_eq]
  exact (local_steps _ _ (y:=passes v d) (fun k _ _ =>
    elapsed v a b u (by omega))).trans z

variable (h : Pair) (p : Script)

theorem load_test (a : n<m) (b : i≤n) (e : Pair) :
    let y := compare (seed h p) n m i 3 e
    Output y (port i) (address h p i) e ∧ First y (i+1) (select (address h p i) e) (p (i+1)) := by
  refine ⟨(route_test h p i e).agree ?_,(resume h p i e).first.agree ?_⟩
  all_goals exact fun _ c => computed _ a b (by decide) e (Nat.lt_of_lt_of_le c (room (by omega)))

theorem middle_test (a : n<m) (b : i≤n) (r : Pair) :
    let y := compare (seed h p) n m i 2 r
    Repeat y (port i) (address h p i) (p i) r ∧
      First y (i+1) (control (address h p i) (p i) r) (p (i+1)) := by
  refine ⟨((active h p i).packet.again r).1.agree ?_,((active h p i).again r).first.agree ?_⟩
  all_goals exact fun _ c => computed _ a b (by decide) r (Nat.lt_of_lt_of_le c (room (by omega)))

theorem routed (a : n<m) (b : i≤n) (c : (p i).b=false) (r : Pair) :
    let y := compare (seed h p) n m i 2 r
    read y (port i)=toggle (address h p i) r ∧
    y (port i+53)=(read y (port i)).b ∧ First y (i+1) (read y (port i)).b (p (i+1)) := by
  obtain ⟨g,t⟩ := middle_test h p a b r
  dsimp only
  rw [g.data,← from_high _ _ _ c]
  exact ⟨rfl,g.sent,t⟩

theorem choice_iff (d : Pair) (s t : Bool) : interim s d=interim t d ↔ s=t := by
  cases s <;> cases t <;> simp [interim,toggle,invert]

theorem only_selected (a : n<m) (b : i≤n) (e f : Pair) :
    read (compare (seed h p) n m i 3 e) (port (i+1))=
      read (compare (seed h p) n m i 3 f) (port (i+1)) ↔
      select (address h p i) e=select (address h p i) f := by
  rw [(load_test h p a b e).2.data,(load_test h p a b f).2.data,choice_iff]

theorem only_high (a : n<m) (b : i≤n) (c : (p i).b=false) (e f : Pair) :
    read (compare (seed h p) n m i 2 e) (port (i+1))=
      read (compare (seed h p) n m i 2 f) (port (i+1)) ↔ e.b=f.b := by
  rw [(middle_test h p a b e).2.data,(middle_test h p a b f).2.data,choice_iff,
    from_high _ _ _ c,from_high _ _ _ c]
  cases address h p i <;> simp [toggle]

end Rule30.Twin.Dual.Borrow
