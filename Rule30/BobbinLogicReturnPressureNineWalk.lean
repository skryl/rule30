import Rule30.BobbinLogicReturnPressureNine

/-! The controller alone fixes the next possible pair of nine-sweep
histories. Any finite walk through the resulting deterministic graph
lifts backwards to arbitrarily large literal packet populations. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pressure.Nine
open Action (act below)
open Ages.Fold (root)
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def locate (d p : Digit) : Site :=
  ⟨(d.val + 5*((p.val + (if d.val<3 then 0 else 4))%5))%25,Nat.mod_lt _ (by decide)⟩

theorem location (d p : Digit) : slot (locate d p)=d ∧ cursor (locate d p)=p :=
  by decide +revert +kernel

theorem recover (i : Site) : locate (slot i) (cursor i)=i := by decide +revert +kernel

structure Cut where
  start : Site
  stop : Digit
  control : Tape

def choice (s : Cut) := locate s.stop ((trace s.start).tail.headD 0 - root s.control)
def out (s : Cut) := act s.control (trace (choice s))

def step (s : Cut) : Cut :=
  ⟨locate (target s.start) ((out s).getLastD 0),target (choice s),below s.control (trace (choice s))⟩

def enabled (s : Cut) := link s.control s.start (choice s) (step s).start

def fits (s : Cut) (m : Nat) := slot (reach s.start m)=s.stop

def bank (s : Cut) (m : Nat) := loaded s.start m s.control

instance (s : Cut) : Decidable (enabled s) := by unfold enabled link; infer_instance

/-- For a fixed word at this cut, testing any other phase pair cannot
give a different successful successor. -/
theorem forced {s : Cut} {j k : Site} (g : slot j=s.stop) (h : link s.control s.start j k) :
    choice s=j ∧ (step s).start=k := by
  have t : (trace s.start).tail≠[] := by
    intro u
    have r := (stamp s.start).2
    rw [u] at r
    have f := (stamp s.start).1
    rw [←r] at f
    simp at f
  have a := h.2
  rw [←(stamp j).2,act] at a
  have c : cursor j+root s.control=(trace s.start).tail.headD 0 := by
    have e := congrArg (fun w : Tape => w.headD 0) a
    rw [Action.translate] at e
    cases b : (trace s.start).tail with
    | nil => exact (t b).elim
    | cons p w => rw [b] at e; exact e
  have v : choice s=j := by
    rw [choice,←g,←c,show ∀a b : Digit,a+b-b=a by decide,recover]
  refine ⟨v,?_⟩
  have z : (out s).getLastD 0=cursor k := by rw [out,v,h.2]; simp
  rw [step,z,←h.1,recover]

theorem distance (i : Site) (n : Nat) :
    (reach i n).val=(i.val+n)%25 ∧
    (slot (reach i n)).val=((slot i).val+n)%5 ∧
    (target (reach i n)).val=((target i).val+retained i n)%5 := by
  induction n generalizing i with
  | zero =>
    simp only [reach,retained,Nat.add_zero,Nat.mod_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt (slot i).isLt,Nat.mod_eq_of_lt (target i).isLt,and_self]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih (i+1)
    rw [reach,a,b,c,cycle,retained]
    have j (d : Digit) : (d+1).val=(d.val+1)%5 := rfl
    have u : (i+1).val=(i.val+1)%25 := rfl
    rw [u,j,Nat.mod_add_mod,Nat.mod_add_mod]
    rcases sent i with ⟨e,h⟩|⟨e,h⟩
    · rw [e,h]; omega
    rw [e,h,j,Nat.mod_add_mod]
    omega

theorem small (i : Site) (n : Nat) : retained i n≤n := by
  induction n generalizing i with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [retained]
    have a := ih (i+1)
    rcases sent i with ⟨h,_⟩|⟨h,_⟩ <;> omega

theorem liftStep {s : Cut} (h : enabled s) {m : Nat} (l : 5≤m) (v : fits (step s) m) :
    ∃n, m≤n ∧ fits s n ∧ turns (bank s n) 9=bank (step s) m := by
  let i := s.start
  let j := choice s
  let k := (step s).start
  let r := (j.val+25-i.val)%25
  have d : reach i r=j := by
    apply Fin.ext
    rw [(distance i r).1]
    unfold r
    omega
  have a : retained i r≤5 := by
    have w := (plus i r (25-r)).2
    rw [Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0<25))),(lap i).2] at w
    omega
  have e : slot k=target i := h.1
  have t : slot (reach k m)=target j := v
  have u := (distance k m).2.1
  rw [t,e,←d,(distance i r).2.2] at u
  let q := (m-retained i r)/5
  have f : 5*q+retained i r=m := by unfold q;omega
  obtain ⟨b,c⟩ := divide i q r
  rw [d] at b
  rw [f] at c
  refine ⟨25*q+r,c ▸ small i (25*q+r),?_,?_⟩
  · change slot (reach i (25*q+r))=_
    rw [b]
    exact (location _ _).1
  have z := run h b
  rw [c] at z
  exact z

inductive Walk : Cut → Nat → Cut → Prop where
  | nil (s) : Walk s 0 s
  | cons {s t n} (h : enabled s) (v : Walk (step s) n t) : Walk s (n+1) t

theorem lift {s t : Cut} {n m : Nat} (w : Walk s n t) (l : 5≤m) (v : fits t m) :
    ∃k, m≤k ∧ fits s k ∧ turns (bank s k) (9*n)=bank t m := by
  induction w with
  | nil => exact ⟨m,Nat.le_refl _,v,rfl⟩
  | cons h _ ih =>
    obtain ⟨k,g,u,z⟩ := ih v
    obtain ⟨b,a,d,r⟩ := liftStep h (Nat.le_trans l g) u
    exact ⟨b,Nat.le_trans g a,d,by rw [Nat.mul_succ,Nat.add_comm,turns.add,r,z]⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pressure.Nine
