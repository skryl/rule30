import Rule30.HiddenTileHollyApexClear

/-! Rolling recognition along the interrupted trajectory. Each edit
is beyond the sensor's light cone until the end of that turn.
Starting with the next launch, a cleared alarm becomes a quiet
pending visit that can be retransmitted. -/
namespace Rule30.TagRelay.Apex.Repeater.Clear

def segment (x : Row) (b : Bool) (t : Nat) :=
  if b=true ∧ 541271<t then run (fault x) (t-541271) else run x t

def trajectory (x : Row) (loss : Mask) (t : Nat) :=
  segment (board x loss (t/length)) (loss (t/length)) (t%length)

def column (x : Row) (loss : Mask) (t : Nat) := trajectory x loss t sensor

def heard (x : Row) (loss : Mask) (t : Nat) :=
  Fixed.signature (column x loss) t=true ∧
    ∀j : Fin 486,column x loss (t+probe j)=true

variable {x : Row} {f : Feed} {m : Mask} {r : Active} {t : Nat}

theorem endSegment (x : Row) (b : Bool) : segment x b length=serve x b := by
  cases b <;> simp only [segment,serve, Bool.false_eq_true,and_false,false_and,if_false,if_true]
  rw [if_pos ⟨trivial,by decide⟩]
  rfl

theorem unedited (x : Row) (t : Nat) :
    trajectory x (fun _ => false) t=run x t := by
  rw [trajectory,segment,if_neg (by simp),clean,←run_add,Nat.div_add_mod]

theorem ordinary (x : Row) (t : Nat) : heard x (fun _ => false) t ↔ detected x t := by
  have e : column x (fun _ => false)=(fun u => run x u sensor) := by
    funext u;rw [column,unedited]
  rw [heard,e]
  rfl

theorem safe (x : Row) (b : Bool) (l : t≤length) : segment x b t sensor=run x t sensor := by
  rw [segment]
  split
  · rename_i e
    have a : run x t=run (run x 541271) (t-541271) := by
      rw [←run_add,Nat.add_sub_of_le (by omega)]
    rw [a]
    apply light_cone
    intro j _ u
    rw [fault,erase,if_neg (by unfold sensor at u;unfold length at l;omega)]
  rfl

theorem atTick (x : Row) (loss : Mask) (k : Nat) (h : t<length) :
    trajectory x loss (length*k+t)=segment (board x loss k) (loss k) t := by
  rw [trajectory,show (length*k+t)/length=k by unfold length at *;omega,
    show (length*k+t)%length=t by unfold length at *;omega]

theorem read (x : Row) (loss : Mask) (k : Nat) (h : t<length) :
    column x loss (length*k+t)=run (board x loss k) t sensor := by
  rw [column,atTick _ _ _ h,safe _ _ (by omega)]

theorem pulse (g : Start x f m r) (loss : Mask) (k : Nat) :
    (flag (trajectory x loss (length*k+662))=true ↔ queue f r k=[] ∧ live m loss k=true) ∧
    (column x loss (length*k+2115)=true ↔ queue f r k=[] ∧ live m loss k=true) := by
  have b := restored g loss k
  rw [atTick _ _ _ (by decide),segment,if_neg (by omega),b.fields.2.1,read _ _ _ (by decide),
    b.bit,decide_eq_true_eq,hit]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem within (g : Start x f m r) (loss : Mask) (k : Nat) (l : t<length) :
    heard x loss (length*k+t) ↔ (queue f r k=[] ∧ live m loss k=true) ∧ t=2109 := by
  have v := restored g loss k
  constructor
  · intro h
    by_cases a : t+6≤last
    · have e (j : Nat) (q : j≤6) :
          column x loss (length*k+t+j)=Fixed.tone (phase (here f (live m loss) r k)) (t+j) := by
        rw [Nat.add_assoc,read _ _ _ (by unfold last length at *;omega),v.good _ (by omega)]
      have d := h.1
      rw [Fixed.signature,show column x loss (length*k+t)=_ from e 0 (by decide),
        e 1 (by decide),e 2 (by decide),e 3 (by decide),e 4 (by decide),
        e 5 (by decide),e 6 (by decide)] at d
      have c := (Fixed.unique (phase (here f (live m loss) r k)) t).mp d
      rwa [alarm,hit] at c
    obtain ⟨j,b,c⟩ := cover (length-t) (by omega) (by unfold length last at *;omega)
    have z := h.2 j
    rw [show length*k+t+probe j=length*(k+1)+(t+probe j-length) by rw [Nat.mul_succ];omega,
      read _ _ _ (by unfold length at *;omega),
      (restored g loss (k+1)).good.blank _ (by omega) (by omega)] at z
    contradiction
  rintro ⟨a,rfl⟩
  have u := (alarm _).mpr ((hit _ _ _ _).mpr a)
  have b := v.good
  rw [u] at b
  have z (j : Nat) (p : j≤147043) :
      column x loss (length*k+2109+j)=Fixed.tone 5 (2109+j) := by
    rw [Nat.add_assoc,read _ _ _ (by unfold length;omega),b _ (by unfold last;omega)]
  constructor
  · rw [Fixed.signature,show column x loss (length*k+2109)=_ from z 0 (by decide),
      z 1 (by decide),z 2 (by decide),z 3 (by decide),z 4 (by decide),z 5 (by decide),
      z 6 (by decide)]
    exact (Fixed.unique 5 2109).mpr ⟨rfl,rfl⟩
  intro j
  exact (z (probe j) (by unfold probe;omega)).trans (Repeater.high j)

theorem rolling (g : Start x f m r) (loss : Mask) (t : Nat) :
    heard x loss t ↔ ∃k,t=length*k+2109 ∧ queue f r k=[] ∧ live m loss k=true := by
  constructor
  · intro w
    have h := Nat.div_add_mod t length
    have l : t%length<length := Nat.mod_lt _ (by decide)
    obtain ⟨a,b⟩ := (within g loss (t/length) l).mp
      (h.symm ▸ w : heard x loss (length*(t/length)+t%length))
    exact ⟨_,h.symm.trans (congrArg _ b),a⟩
  rintro ⟨k,rfl,z⟩
  exact (within g loss k (by decide)).mpr ⟨z,rfl⟩

end Rule30.TagRelay.Apex.Repeater.Clear
