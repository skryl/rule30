import Rule30.TrackChimeFrostFlightOnlineFront

/-! The comparison also yields the next marker. For a live word
the shorter flight always stops at the second level of the current
three-level group. No future calibration is used. -/
namespace Rule30.TrackChime.Frost.Flight.Online
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

variable {w : Word} {i : Nat} {u : Word} {n b c s r : Nat}

theorem factor (g : At w i u n) :
    ∃a,age w+n=2^(3*i+Snap.depth u.head?)*a ∧ a%2=1 := by
  obtain ⟨a,e,l⟩ := Snap.digit u 0 (fun _ => rfl)
  rw [Nat.zero_mul,Nat.add_zero] at e
  refine ⟨a,?_,l⟩
  rw [g,Snap.beginTime,e,unitAt,Nat.pow_add,Nat.mul_assoc,
    Nat.mul_comm (2^(3*i)),Nat.mul_assoc,Nat.mul_comm a]

theorem first (g : At w i u n) (v : breaks (seed w) n s) : s=depth (3*i+Snap.depth u.head?) := by
  obtain ⟨a,e,l⟩ := factor g
  exact value w n i _ a e l v

theorem third (g : At w i u n) (h : Triple (seed w) (marker i) n b c s r) :
    age w+c=2^(3*i)*(1+Snap.pack u+2) := by
  have a := (gap _ _ _ _ g h).2
  rw [a,←Nat.add_assoc,←Nat.add_assoc,g,Snap.beginTime,unitAt,Nat.mul_add,
    Nat.mul_two,Nat.mul_comm (1+Snap.pack u),Nat.add_assoc]

theorem empty (g : At w i [] n) (h : Triple (seed w) (marker i) n b c s r) :
    s=r := by
  rw [first g h.first]
  exact (value w c i 0 3 (third g h) (by decide) h.last).symm

theorem low (g : At w i (false::u) n) (h : Triple (seed w) (marker i) n b c s r) :
    s=depth (3*i+1) ∧ s<r := by
  have a := third g h
  have d : 2^(3*i+3) ∣ age w+c := by
    rw [a,Nat.pow_add,Snap.pack]
    refine ⟨1+Snap.pack u,?_⟩
    rw [Nat.mul_assoc]
    apply congrArg (fun k : Nat => 2^(3*i)*k)
    simp [Snap.letter];omega
  obtain ⟨_,_,_,_,f⟩ := stamp w c
  have v := (f _).1.mp ((through w c (3*i+3)).mpr d)
  have y := (f _).2.mp h.last
  have z := first g h.first
  rw [List.head?_cons,Snap.depth] at z
  have := ordered (3*i+1) (3*i+3) (by omega)
  exact ⟨z,by omega⟩

theorem high (g : At w i (true::u) n) (h : Triple (seed w) (marker i) n b c s r) :
    r=depth (3*i+1) ∧ r<s := by
  have a := third g h
  have d : age w+c=2^(3*i+1)*(3+4*Snap.pack u) := by
    rw [a,Nat.pow_add,Snap.pack,Nat.mul_assoc]
    apply congrArg (fun k : Nat => 2^(3*i)*k)
    simp [Snap.letter];omega
  have y := value w c i 1 _ d (by omega) h.last
  have z := first g h.first
  rw [List.head?_cons,Snap.depth] at z
  have := ordered (3*i+1) (3*i+2) (by omega)
  exact ⟨y,by omega⟩

theorem decision (g : At w i u n) (h : Triple (seed w) (marker i) n b c s r) :
    compare s r=u.head? := by
  cases u with
  | nil => rw [compare,if_pos (empty g h)];rfl
  | cons a u =>
    cases a
    · have := low g h
      rw [compare,if_neg (by omega),decide_eq_false (by omega)];rfl
    have := high g h
    rw [compare,if_neg (by omega),decide_eq_true (by omega)];rfl

theorem update (g : At w i u n) (h : Triple (seed w) (marker i) n b c s r) (l : u≠[]) :
    revised s r=marker (i+1) := by
  obtain ⟨a,u,rfl⟩ := List.exists_cons_of_ne_nil l
  rw [revised,marker]
  cases a
  · have e := low g h
    rw [Nat.min_eq_left (Nat.le_of_lt e.2),e.1]
  have e := high g h
  rw [Nat.min_eq_right (Nat.le_of_lt e.2),e.1]

end Rule30.TrackChime.Frost.Flight.Online
