import Rule30.RingReleaseSweepPhysical

/-! At an arbitrary visit, the altered reference release and the
ordinary release differ only at the selected active operands. The
reference is used only to analyze a physical intervention. -/
namespace Rule30.RingRelease.Sweep
open RingScan
set_option Elab.async false
set_option maxHeartbeats 1200000

def select (k : Nat) (e : Tape) : Tape := fun j => if j≤k then e j else false

variable {n j k i : Nat}

theorem samePin (h : j<n) (u : i<length j) (l : k<n) (e : Tape) :
    (∃r≤k,e r=true ∧ base n j+i=pin n r) ↔
      j≤k ∧ e j=true ∧ i=tap (delay j) := by
  constructor
  · rintro ⟨r,a,b,c⟩
    have y := inside h
    have z := inside (show r<n by omega)
    rcases Nat.lt_trichotomy j r with w|w|w
    · have := apart w (show r<n by omega);omega
    · subst r
      exact ⟨a,b,by unfold pin base at c;omega⟩
    have := apart w h;omega
  rintro ⟨a,b,rfl⟩
  exact ⟨j,a,b,rfl⟩

theorem different (f : Program) (e : Tape) (l : k<n) (b : i<size n) :
    passes (board f (select k e) n) (depth k) i≠passes (board f dark n) (depth k) i ↔
      ∃r≤k,e r=true ∧ i=pin n r := by
  obtain ⟨j,h,a,u⟩ := cover b
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le a
  have w : i<length j := by omega
  rw [samePin h w l]
  by_cases t : j≤k
  · rw [available _ _ t l w,available _ _ t l w,record,record,literal,literal,
      select,if_pos t,show dark j=false by rfl]
    have q (v x : Bool) : (v ^^ x)≠v ↔ x=true := by cases v <;> cases x <;> decide
    by_cases p : i=tap (delay j)
    · simp [delta,p,t,q]
    simp [delta,p]
  rw [pending _ _ (by omega) h w,pending _ _ (by omega) h w,record,record,select,
    if_neg t,show dark j=false by rfl]
  simp [t]

theorem contact (f : Program) (e : Tape) (l : k<n) (i : Int) (h : ↑(arrival n k)-↑(size n)<i) :
    run (row (board f (select k e) n)) (arrival n k) i≠run (line f n) (arrival n k) i ↔
      ∃r≤k,e r=true ∧ i=Link.site (arrival n k) (pin n r) := by
  let t := arrival n k
  by_cases a : ↑t<i
  · have g (x : Tape) : run (row x) t i=false := by
      have z := Cascade.ahead (row x) 0 (blank x) t (↑t-i) (by omega)
      rw [Cascade.frame,show (0:Int)+↑t-(↑t-i)=i by omega] at z
      exact z
    rw [line,g,g]
    exact iff_of_false (by simp) (by rintro ⟨r,_,_,v⟩;unfold Link.site at v;unfold t at a;omega)
  let m := (↑t-i).toNat
  have v : m<size n := by unfold m;unfold t at *;omega
  have w (x : Tape) : run (row x) t i=passes x (depth k) m := by
    have s := bounds l
    have r := Link.forward x (budget n k) (depth k) m
      (by unfold budget;omega) (by unfold budget;omega)
    change Link.view _ t _=_ at r
    rw [Link.view,Link.site,show ↑t-(m:Int)=i by unfold m;omega] at r
    exact r
  rw [line,w,w,different f e l v]
  apply exists_congr;intro j;apply and_congr_right';apply and_congr_right'
  unfold Link.site m t;unfold t at a;omega

end Rule30.RingRelease.Sweep
