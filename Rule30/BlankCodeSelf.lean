import Rule30.BlankCodePeriods

/-!
An exact self-encoding would take the all-ones row to a periodic
row dying after one macro update. Encoding it a second time forces
the first encoded row to have a period not divisible by three.
Hence that row is uniform, which contradicts the third cell of a
moving edge.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

def Self (m : Nat) (w : Row) :=
  ∀ x : Row, run (code m w x) m=code m w (step x)

theorem Self.after (s : Self m w) (x : Row) (t : Nat) :
    run (code m w x) (m*t)=code m w (run x t) := by
  induction t with
  | zero => simp [run]
  | succ t ih => rw [Nat.mul_succ,run_add,ih,s,run]

theorem First.recover (f : First m w b) (h : Period (code m w x) (n*m)) :
    Period x n := by
  intro j
  have e := h (j*↑m + b)
  rw [Int.natCast_mul,show j*↑m+b+↑n*↑m=(j+↑n)*↑m+b by rw [Int.add_mul];omega,
    place _ _ _ f.lo f.hi,place _ _ _ f.lo f.hi,f.on,Bool.and_true,Bool.and_true] at e
  exact e

theorem Self.flat (s : Self m w) (f : First m w b) :
    code m w (uniform true)=uniform true := by
  let y := code m w (uniform true)
  have z : run y m=uniform false := by rw [s];rfl
  have r : ∃a, y=uniform a := by
    by_cases d3 : 3 ∣ m
    · let p := 2^((m*m+1)/2)
      have dead : run (code m w y) (m*m)=uniform false := by rw [s.after,z];rfl
      have a : Period (code m w y) (3*p) := blank_period dead
      have q : Period y p := by
        apply f.recover
        obtain ⟨d,eq⟩ := d3
        rw [show p*m=3*p*d by rw [eq, Nat.mul_left_comm, Nat.mul_assoc]]
        exact a.times d
      exact q.constant (dyadic _) z
    · have q : Period y m := by
        have l := f.lo
        have u := f.hi
        intro i
        unfold y
        rw [show i+↑m=i+1*↑m by omega,shifted _ _ (by omega)]
        rfl
      exact q.constant d3 z
  obtain ⟨a,e⟩ := r
  have h := congrFun e (0*↑m+b)
  unfold y at h
  rw [place _ _ _ f.lo f.hi,uniform,uniform,f.on] at h
  change true=a at h
  rwa [←h] at e

theorem second (h : Center.Edge x 0) (t : Nat) : run x (t+1) (-↑t)=true := by
  have e := h.after t
  rw [Int.zero_sub] at e
  rw [run,step,localRule,e.1,e.2 _ (by omega)];rfl

theorem third (h : Center.Edge x 0) (hm : 2≤m) :
    run x m (-↑m+2)=false := by
  let t := m-2
  have e := h.after (t+1)
  have a := second h t
  rw [show m=t+1+1 by omega,show -↑(t+1+1:Nat)+2= -↑t by omega,run,step,localRule,
    show -↑t-1=0-↑(t+1:Nat) by omega,e.1,a]
  rfl

theorem no_self (wide : 2≤m) (f : First m w b) (s : Self m w) : False := by
  let x := trial true false
  have full (i : Int) : w (i%↑m)=true := congrFun (s.flat f) i
  have first : Center.Edge (code m w x) 0 := by
    constructor
    · rw [code,full,Int.zero_ediv];rfl
    · intro i hi
      have l : i/↑m<0 := (Int.ediv_lt_iff_lt_mul (by omega)).mpr (by omega)
      simp [code,x,trial,show i/↑m≠0 by omega,show i/↑m≠1 by omega]
  have q := third first wide
  have lo : -1≤(-(m:Int)+2)/↑m := (Int.le_ediv_iff_mul_le (by omega)).mpr (by omega)
  have hi : (-↑m+2:Int)/↑m<1 := (Int.ediv_lt_iff_lt_mul (by omega)).mpr (by omega)
  rw [s,code,full] at q
  rcases show (-(m:Int)+2)/↑m= -1 ∨ (-(m:Int)+2)/↑m=0 by omega with h|h <;>
    rw [h] at q <;> exact Bool.noConfusion (show true=false from q)

end Rule30.BlankCode
