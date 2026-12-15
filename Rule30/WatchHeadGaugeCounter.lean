import Rule30.WatchHeadGaugeLine

/-! A balance represented by the separation between the moving test
and the active pulse. Every result selects +1 or −1. All following
instructions carry the new separation on the same physical orbit. -/
namespace Rule30.HeadGauge
open Packet Plan.Packed Ruler HeadChip

def update (z : Int) (b : Bool) := if b then z-1 else z+1

def balance (z : Int) (q : Bool) (us : Program) :=
  z+↑us.length-2*↑(highs q us)

def Carries (x : Row) (j : Int) (t : Nat) (q : Bool) (z : Int) (s : Tape) :=
  Live x j q s ∧ height j t=14430*z

def Valid (us : Program) (z : Int) (q : Bool) :=
  ∀ a b : Program,us=a++b → 0<balance z q a

def EmptyAt (us : Program) (z : Int) (q : Bool) :=
  ∃ a b : Program,us=a++b ∧ balance z q a=0

variable {x : Row} {j z : Int} {q : Bool} {t : Nat} {s : Tape}

theorem initialized (q : Bool) (s : Tape) :
    Carries (input q s) 0 0 q 1 s := ⟨launch q s,by decide⟩

theorem amount {j : Int} {t : Nat} (b : Bool) :
    height (j-962) (t+cost b)=height j t+(if b then -14430 else 14430) := by
  cases b <;> simp [height,cost] <;> omega

theorem balance_nil (z : Int) (q : Bool) : balance z q []=z := by simp [balance,highs]

theorem balance_cons (u : Job) (us : Program) (z : Int) (q : Bool) :
    balance z q (u::us)=balance (update z (u.act q)) (u.act q) us := by
  rw [balance,balance,List.length_cons,highs]
  cases u.act q <;> simp [update] <;> omega

theorem balance_append (a b : Program) (z : Int) (q : Bool) :
    balance z q (a++b)=balance (balance z q a) (answer q a) b := by
  induction a generalizing z q with
  | nil => rw [List.nil_append,balance_nil,answer]
  | cons u us ih => rw [List.cons_append,balance_cons,balance_cons,answer,ih]

theorem elapsed_append (a b : Program) (q : Bool) :
    elapsed q (a++b)=elapsed q a+elapsed (answer q a) b := by
  induction a generalizing q with
  | nil => rw [List.nil_append,elapsed,answer,Nat.zero_add]
  | cons u us ih => rw [List.cons_append,elapsed,elapsed,answer,ih,Nat.add_assoc]

theorem Carries.next (u : Job) (h : Carries x j t q z (u.build s)) :
    Carries (frame x (cost (u.act q))) (j-962) (t+cost (u.act q)) (u.act q)
      (update z (u.act q)) s := by
  refine ⟨timed u h.1,?_⟩
  rw [amount,h.2]
  cases u.act q <;> simp [update] <;> omega

theorem Carries.advance (us : Program) (h : Carries x j t q z (load us s)) :
    Carries (frame x (elapsed q us)) (j-962*↑us.length) (t+elapsed q us)
      (answer q us) (balance z q us) s := by
  induction us generalizing x j t q z with
  | nil => simpa [elapsed,answer,balance_nil,origin] using h
  | cons u us ih =>
    rw [load] at h
    rw [elapsed,add,answer,balance_cons,List.length_cons,←Nat.add_assoc,
      show j-962*↑(us.length+1:Nat)=j-962-962*↑us.length by omega]
    exact ih (h.next u)

theorem Carries.marker (h : Carries x j t true 0 s) : lit x t :=
  bright h.1 (by rw [h.2];rfl)

theorem Carries.wait (u : Job) (h : Carries x j t q z (u.build s)) (l : 0<z) :
    Quiet x t (cost (u.act q)) :=
  movingOff u h.1 (by rw [h.2];omega)

theorem Carries.raw (h : Carries x j t q z s) :
    x (j+3)=q ∧ j-line t=(14430*z)/1351 := by
  have a := h.2
  unfold height at a
  exact ⟨h.1.raw,by unfold line;omega⟩

theorem Carries.diagnostic (h : Carries x j t q z s) (b : Bool) :
    Carries (alter x j b) j t b z s := ⟨h.1.alter b,h.2⟩

theorem Valid.start {us : Program} (h : Valid us z q) : 0<z := by
  have a := h [] us rfl
  rwa [balance_nil] at a

theorem Valid.finish {us : Program} (h : Valid us z q) : 0<balance z q us :=
  h us [] (List.append_nil _).symm

theorem Valid.rest {u : Job} {us : Program} (h : Valid (u::us) z q) :
    Valid us (update z (u.act q)) (u.act q) := by
  intro a b e
  rw [←balance_cons]
  exact h (u::a) b (by rw [e,List.cons_append])

theorem Valid.quiet {us : Program} (v : Valid us z q)
    (h : Carries x j t q z (load us s)) : Quiet x t (elapsed q us) := by
  induction us generalizing x j t z q with
  | nil => exact fun _ l => by rw [elapsed] at l;omega
  | cons u us ih =>
    rw [load] at h
    rw [elapsed]
    exact quietJoin (h.wait u v.start) (ih v.rest (h.next u))

end Rule30.HeadGauge
