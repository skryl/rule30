import Rule30.WatchHeadChipClock

/-! The terminal pulse closes the gap by precisely one site per
clock if the answer is high. A low terminal pulse instead falls
farther behind, so the complete infinite run stays dark. -/
namespace Rule30.HeadChip
open Packet Plan.Packed Ruler
open HeadLift (Rail Quiet)

def blank : Tape := fun _ => .pace

theorem blank_put : put .pace blank=blank := by
  funext i
  cases i <;> rfl

variable {x : Row} {j : Int} {q : Bool} {t : Nat}

theorem executeAll (us : Program) (h : Live x j q (load us blank))
    (g : 256≤gap j t) :
    Dark x t (elapsed q us) ∧ 256≤gap (j-962*↑us.length) (t+elapsed q us) := by
  induction us generalizing x j q t with
  | nil => simpa [Dark,elapsed] using g
  | cons u us ih =>
    rw [load] at h
    have a := clockGap (u.act q) j t
    have b := ih (timed u h) (t:=t+cost (u.act q)) (by omega)
    rw [elapsed,List.length_cons,
      show j-962*↑(us.length+1:Nat)=j-962-962*↑us.length by omega,←Nat.add_assoc]
    exact ⟨(programOff u h g).join b.1,b.2⟩

theorem escaped (h : Live x j false blank) (g : 256≤gap j t) (u : Nat) :
    ¬seen (frame x u) (t+u) := by
  induction u using Nat.strongRecOn generalizing x j t with
  | ind u ih =>
    by_cases l : u<173
    · exact h.shield g u l
    have a : Live (frame x 173) (j-233) false blank := h.step
    have b := slowGap j t
    rw [show u=173+(u-173) by omega,add,←Nat.add_assoc]
    exact ih (u-173) (by omega) a (by omega)

theorem meet (h : Live x j true blank) (k : Nat) (g : gap j t=↑k) :
    seen (frame x (158*k)) (t+158*k) := by
  induction k generalizing x j t with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,origin]
    exact Live.coincide (s:=blank) (by rw [blank_put];exact h) g
  | succ k ih =>
    have a : Live (frame x 158) (j-233) true blank := h.step
    rw [show 158*(k+1)=158+158*k by omega,add,←Nat.add_assoc]
    exact ih a (by rw [fastGap];omega)

def finish (us : Program) (q : Bool) :=
  elapsed q us + 158*(gap (-962*↑us.length) (elapsed q us)).toNat

theorem waits (us : Program) (h : Live x 0 q (load us blank)) :
    ∀ t<elapsed q us,¬report x t := by
  have a := (executeAll us h (t:=0) (by decide)).1
  intro t l
  rw [←sight]
  simpa only [Nat.zero_add] using a t l

theorem positive (us : Program) (h : Live x 0 q (load us blank)) (a : answer q us=true) :
    report x (finish us q) := by
  have g := (executeAll us h (t:=0) (by decide)).2
  have e := carry us h
  rw [a] at e
  simp only [Int.zero_sub,Nat.zero_add,←Int.neg_mul] at e g
  rw [←sight,finish,add]
  apply meet e
  omega

theorem exactly (us : Program) (h : Live x 0 q (load us blank)) :
    (∃ t,report x t) ↔ answer q us=true := by
  refine ⟨?_,fun a => ⟨_,positive us h a⟩⟩
  rintro ⟨t,m⟩
  by_cases l : t<elapsed q us
  · exact False.elim (waits us h t l m)
  cases a : answer q us with
  | true => rfl
  | false =>
    have g := (executeAll us h (t:=0) (by decide)).2
    have e := carry us h
    rw [a] at e
    rw [Nat.zero_add] at g
    exfalso
    apply escaped e g (t-elapsed q us)
    rw [←add,Nat.add_sub_of_le (by omega)]
    exact sight.mpr m

theorem firstReport (us : Program) (h : Live x 0 q (load us blank))
    (a : answer q us=true) :
    ∃ r,668*us.length≤r ∧ r≤finish us q ∧ report x r ∧ ∀ v<r,¬report x v := by
  suffices ∀ n,report x n →
      ∃ r,668*us.length≤r ∧ r≤n ∧ report x r ∧ ∀ v<r,¬report x v from
    this _ (positive us h a)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u
    by_cases l : ∃ v<n,report x v
    · obtain ⟨v,lt,y⟩ := l
      obtain ⟨r,b,d,w,k⟩ := ih v lt y
      exact ⟨r,b,by omega,w,k⟩
    have m : elapsed q us≤n := Nat.le_of_not_gt (fun e => waits us h _ e u)
    exact ⟨n,Nat.le_trans (count q us).2 m,Nat.le_refl _,u,fun v r z => l ⟨v,r,z⟩⟩

end Rule30.HeadChip
