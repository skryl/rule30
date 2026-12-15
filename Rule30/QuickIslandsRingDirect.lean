import Rule30.QuickIslandsRingOccupancy

/-! Direct marks are read in input order. The initial and
final toggles place the register at the required polarity. -/
namespace Rule30.Quick.Islands.Ring.Tag
open Decade (Rail)

def direct : Nat → Tape → Rail → Rail
  | _,[],r => (toggle true).west r
  | j,b::w,r => (inspect (decide (j%6=5) && b)).west (direct (j+1) w r)

def controller (w : Tape) := (toggle true).west (direct 0 w (calibrate w))

def start (w : Tape) := Decade.packed (controller w) (seed false)

def whenDirect (i : Nat) := 240*(i+1)+77
def resetAt (w : Tape) := 240*(w.length+2)
def ready (w : Tape) := resetAt w+(240*w.length+240)

variable {w v : Tape} {x : Row} {j : Nat} {r s : Rail}

private theorem perform {o : Op} {b : Bool} (h : State (o.west r) b x) :
    State r (o.next b) (run x 240) ∧
    ∀ t<240,watch.fires (run x t) ↔ o.report b=true ∧ t=77 := by
  have g := Islands.step o.first o.second (r:=r) h
  refine ⟨g.2.1,?_⟩
  intro t l
  rw [g.1 _ l,Op.report,Bool.and_eq_true,and_assoc]
  cases (b ^^ o.first) <;> simp

theorem direct_end (h : State (direct j w r) true x) :
    State r false (run x (240*(w.length+1))) := by
  induction w generalizing j x with
  | nil => exact (perform h).1
  | cons b w ih =>
    rw [direct] at h
    have g := (perform h).1
    rw [inspect_next] at g
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add]
    exact ih g

theorem direct_length (h : State (direct j w r) true x)
    (g : State (direct j v s) true x) : w.length=v.length := by
  induction w generalizing v j x with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      rw [direct] at g
      have y := (perform g).1
      rw [inspect_next] at y
      have m : run x 240 7=false := (direct_end h).read.1
      exact False.elim (Bool.false_ne_true (m.symm.trans y.read.1))
  | cons b w ih =>
    rw [direct] at h
    have y := (perform h).1
    rw [inspect_next] at y
    cases v with
    | nil =>
      have m : run x 240 7=false := (direct_end g).read.1
      exact False.elim (Bool.false_ne_true (m.symm.trans y.read.1))
    | cons c v =>
      rw [direct] at g
      have z := (perform g).1
      rw [inspect_next] at z
      rw [List.length_cons,List.length_cons,ih y z]

theorem direct_events (h : State (direct j w r) true x) (t : Nat) (l : t<240*(w.length+1)) :
    watch.fires (run x t) ↔
      ∃ i<w.length,(j+i)%6=5 ∧ bit w i=true ∧ t=240*i+77 := by
  induction w generalizing j x t with
  | nil =>
    have y := (perform h).2 t l
    simpa using y
  | cons b w ih =>
    rw [direct] at h
    obtain ⟨y,a⟩ := perform h
    rw [inspect_next] at y
    by_cases c : t<240
    · rw [a _ c,inspect_report,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨p,m⟩,_⟩,e⟩
        exact ⟨0,by simp,p,m,e⟩
      rintro ⟨i,f,p,m,e⟩
      have g : i=0 := by omega
      subst i
      exact ⟨⟨⟨p,m⟩,rfl⟩,e⟩
    rw [List.length_cons] at l
    have q := ih y (t-240) (by omega)
    rw [←run_add,Nat.add_sub_of_le (by omega)] at q
    rw [q]
    constructor
    · rintro ⟨i,p,g,e,a⟩
      exact ⟨i+1,by simpa using p,by rw [show j+(i+1)=j+1+i by omega,g],e,by omega⟩
    rintro ⟨i,p,g,e,a⟩
    cases i with
    | zero => omega
    | succ i =>
      exact ⟨i,by simpa using p,by rw [show j+1+i=j+(i+1) by omega,g],e,by omega⟩

theorem opener (w : Tape) :
    Silent (start w) 240 ∧
    State (direct 0 w (calibrate w)) true (run (start w) 240) := by
  have h : State ((toggle true).west (direct 0 w (calibrate w))) false (start w) :=
    ⟨_,loaded _,rfl⟩
  have g := perform h
  exact ⟨fun t l k => by have := ((g.2 _ l).mp k).1;contradiction,g.1⟩

theorem occupancy_start (w : Tape) :
    State (calibrate w) false (run (start w) (resetAt w)) := by
  have g := direct_end (opener w).2
  rw [←run_add,show 240+240*(w.length+1)=resetAt w by unfold resetAt;omega] at g
  exact g

theorem unique (a : start w=start v) : w=v := by
  have h := (opener w).2
  rw [a] at h
  have l := direct_length h (opener v).2
  have g := occupancy_start w
  rw [a,show resetAt w=resetAt v by rw [resetAt,resetAt,l]] at g
  exact distinct_data l g (occupancy_start v)

end Rule30.Quick.Islands.Ring.Tag
