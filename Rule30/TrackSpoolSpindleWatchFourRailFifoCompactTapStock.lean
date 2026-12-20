import Rule30.TrackSpoolSpindleWatchFourRailFifoCompactTap

/-!
Prepending arbitrary finite commands to the repeated queue program.
The infinite western field is regular, and every finite portion of
the operation stream is installed from this single field.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact.Tap
open StripPlan (Part)
open StripPlan.Ring (parts field Regular)
set_option maxHeartbeats 6200000
set_option maxRecDepth 6800

def stream : List Part → Nat → Nat → Part
  | [],n,i => plan n i
  | p::_,_,0 => p
  | _::ps,n,i+1 => stream ps n i
def west (ps : List Part) (n : Nat) := field (stream (ps++[plate]) n) 0

theorem periodic (ps : List Part) (n : Nat) :
    StripPlan.Ring.Eventual (stream ps n) ps.length (n+2) := by
  induction ps with
  | nil => exact cycle n
  | cons p ps ih =>
    refine ⟨ih.1,?_⟩
    intro i l
    rw [List.length_cons] at l
    cases i with
    | zero => omega
    | succ i =>
      rw [show i+1+(n+2)=i+(n+2)+1 by omega,stream,stream,ih.2 _ (by omega)]

theorem regular (ps : List Part) (n : Nat) : Regular (west ps n) :=
  StripPlan.Ring.regularField (periodic _ _) 0

theorem valid {ps : List Part} (n : Nat) (h : ∀p∈ps,0<p.width) :
    StripPlan.Ring.Positive (stream ps n) := by
  induction ps with
  | nil => exact positive n
  | cons p ps ih =>
    intro i
    cases i with
    | zero => exact h p (by simp)
    | succ i => exact ih (fun v a => h v (by simp [a])) i

theorem beyond (ps : List Part) (n k r : Nat) :
    parts (stream ps n) (ps.length+r) k=parts (plan n) r k := by
  have g (i : Nat) : stream ps n (ps.length+i)=plan n i := by
    induction ps with
    | nil => rw [List.length_nil,Nat.zero_add,stream]
    | cons p ps ih =>
      rw [List.length_cons,show ps.length+1+i=ps.length+i+1 by omega,stream,ih]
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [parts,parts,g,Nat.add_assoc,ih]

theorem startList (ps : List Part) (n k : Nat) :
    parts (stream ps n) 0 (ps.length+k)=ps++parts (plan n) 0 k := by
  have g (i : Nat) (l : i<ps.length) : ps[i]?=some (stream ps n (0+i)) := by
    rw [Nat.zero_add]
    induction ps generalizing i with
    | nil => simp at l
    | cons p ps ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih _ (by simpa using l)
  rw [peel _ _ k ps g,Nat.zero_add]
  exact congrArg (ps++·) (beyond ps n k 0)

theorem mount {x : Row} {j : Int} {ps : List Part} {n : Nat}
    (h : ∀i : Nat,x (j-1-↑i)=west ps n i) (e : ∀p∈ps,0<p.width) :
    Loaded x j ps n := by
  have s : StripPlan.Ring.Loaded x j (stream (ps++[plate]) n) 0 := h
  have g : ∀p∈ps++[plate],0<p.width := by
    intro p l
    rw [List.mem_append,List.mem_singleton] at l
    rcases l with w|rfl
    · exact e _ w
    decide
  intro k
  have z := s.ready (valid n g) ((ps++[plate]).length+k)
  rw [startList,List.append_assoc,List.singleton_append] at z
  exact z

theorem wide (P : Word) (i n : Nat) (u : List Reel.Op) :
    ∀p∈Reel.codes P i 0 n u,0<p.width := by
  intro p l
  rw [Reel.codes,Burst.codes,List.mem_append,List.mem_append] at l
  rcases l with (v|v)|v
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp v
    exact Nat.zero_lt_succ _
  · unfold Burst.program at v
    rw [List.mem_append] at v
    rcases v with v|v
    · simp [Burst.parts] at v
      rcases v with rfl|rfl|rfl <;> exact Nat.zero_lt_succ _
    generalize decide (2^(0+n)∣i)=b at v
    generalize Burst.odd i (0+n)=d at v
    induction P with
    | nil => simp [Burst.body] at v
    | cons c P ih =>
      rw [Burst.body,List.mem_append] at v
      rcases v with v|v
      · simp [Burst.parts] at v
        rcases v with rfl|rfl|rfl <;> exact Nat.zero_lt_succ _
      exact ih v
  obtain ⟨_,_,t⟩ := List.mem_flatMap.mp v
  simp [Reel.parts] at t
  rcases t with rfl|rfl|rfl <;> exact Nat.zero_lt_succ _

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact.Tap
