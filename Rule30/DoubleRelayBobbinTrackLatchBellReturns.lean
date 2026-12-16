import Rule30.DoubleRelayBobbinTrackLatchBellOrigin

/-! Observe every aligned return. The only intervention is the
externally supplied Boolean pin at the beginning of each round.
The listener itself never sees this pin or the delivery dates. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
open ForwardLoom.B75
set_option Elab.async false

def epoch (D : Nat → Nat) (i : Nat) := D i/524288

def pin (D : Nat → Nat) (n : Nat) : Bool :=
  (List.range (n+1)).any fun i => epoch D i==n

def rounds (x : Row) (u : Nat → Bool) : Nat → Row
  | 0 => x
  | n+1 => run (Meter.setPin (rounds x u n) (u n)) 524288

def stream (x : Row) (u : Nat → Bool) (n : Nat) :=
  sample (run (Meter.setPin (rounds x u n) (u n)) 1)

variable {x : Row} {D : Nat → Nat} {u : Nat → Bool} {i j n : Nat}

theorem exact_date (h : Meter.Schedule D) (i : Nat) :
    524288*epoch D i=D i := Nat.mul_div_cancel' (h.aligned i)

theorem later (h : Meter.Schedule D) : epoch D i<epoch D (i+1) := by
  have a := exact_date h i
  have b := exact_date h (i+1)
  have := h.later i
  omega

theorem ordered (h : Meter.Schedule D) (e : i≤j) : epoch D i≤epoch D j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  clear e
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (Nat.le_of_lt (later h))

theorem rank (h : Meter.Schedule D) (i : Nat) : i≤epoch D i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => have := later h (i:=i);omega

theorem contact (h : Meter.Schedule D) (n : Nat) :
    pin D n=true ↔ ∃i,epoch D i=n := by
  rw [pin,List.any_eq_true]
  simp only [List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨i,_,y⟩
    exact ⟨i,y⟩
  rintro ⟨i,y⟩
  have := rank h i
  exact ⟨i,by omega,y⟩

theorem pulse (h : Meter.Schedule D) (i : Nat) :
    pin D (epoch D i)=true := (contact h _).mpr ⟨i,rfl⟩

theorem pre (h : Meter.Schedule D) (a : n<epoch D 0) : pin D n=false := by
  apply Bool.eq_false_iff.mpr
  intro q
  obtain ⟨j,rfl⟩ := (contact h n).mp q
  exact Nat.not_le_of_gt a (ordered h (Nat.zero_le _))

theorem vacant (h : Meter.Schedule D) (a : epoch D i<n) (b : n<epoch D (i+1)) :
    pin D n=false := by
  apply Bool.eq_false_iff.mpr
  intro q
  obtain ⟨j,rfl⟩ := (contact h n).mp q
  by_cases l : j≤i
  · exact Nat.not_le_of_gt a (ordered h l)
  exact Nat.not_le_of_gt b (ordered h (by omega))

theorem ready (g : Meter.Ready x (Meter.slot 0)) (u : Nat → Bool) (n : Nat) :
    ∃m,Meter.Ready (rounds x u n) m := by
  induction n with
  | zero => exact ⟨_,g⟩
  | succ n ih =>
    obtain ⟨m,a⟩ := ih
    exact ⟨_,a.after (u n)⟩

theorem idle (g : Meter.Ready x (Meter.slot 0)) (e : u n=false) :
    stream x u n=7 := by
  obtain ⟨_,a⟩ := ready g u n
  rw [stream,e,read a,if_neg (by decide)]

theorem stretch (g : Meter.Ready x (Meter.slot 0)) (i m : Nat)
    (e : ∀j,i≤j → j<i+m → u j=false) :
    rounds x u (i+m)=run (rounds x u i) (524288*m) := by
  induction m with
  | zero => rw [Nat.mul_zero];rfl
  | succ m ih =>
    obtain ⟨_,a⟩ := ready g u (i+m)
    rw [←Nat.add_assoc,rounds,e _ (by omega) (by omega),a.pins.2.1,
      ih (fun j l b => e j l (by omega)),Nat.mul_succ,run_add]

theorem at_contact (h : Meter.Schedule D) (g : Meter.Ready x (Meter.slot 0)) (i : Nat) :
    rounds x (pin D) (epoch D i)=Meter.visit x D i := by
  induction i with
  | zero =>
    have a := stretch (u:=pin D) g 0 (epoch D 0) (fun j _ b => pre h (by omega))
    rw [Nat.zero_add,exact_date h] at a
    exact a
  | succ i ih =>
    let m := epoch D (i+1)-(epoch D i+1)
    have b := later h (i:=i)
    have a : epoch D i+1+m=epoch D (i+1) := by unfold m;omega
    have e := stretch (u:=pin D) g (epoch D i+1) m (fun j l t => vacant h l (by omega))
    rw [a,rounds,ih,pulse h,←run_add] at e
    have d : 524288+524288*m=Meter.distance D i := by
      rw [Meter.distance,←exact_date h i,←exact_date h (i+1)]
      omega
    rw [d] at e
    exact e

theorem information (h : Meter.Schedule D) (g : Meter.Ready x (Meter.slot 0)) (i : Nat) :
    stream x (pin D) (epoch D (i+1))=digit D i := by
  rw [stream,at_contact h g,pulse h]
  exact meter h g i

theorem priming (h : Meter.Schedule D) (g : Meter.Ready x (Meter.slot 0)) :
    stream x (pin D) (epoch D 0)≠7 := by
  obtain ⟨_,a⟩ := ready g (pin D) (epoch D 0)
  rw [stream,pulse h,read a,if_pos rfl]
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
