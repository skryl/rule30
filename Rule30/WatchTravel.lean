import Rule30.WatchScale

/-!
Finite passes can be certified by the raw prefix alone. These
lemmas lift the result to any number of leading wall blocks.
-/
namespace Rule30.Watched.Control.Edge

open Store Store.Replay Store.Banks

def commands (t : Nat) := List.replicate t 3
def go (t x : Nat) := feed (plan (commands t)) x
def safe (t x : Nat) := legal (commands t) x

variable {p q : Machine} {x y n t : Nat} {m b : Bool}

theorem time (t : Nat) : (plan (commands t)).length=4*t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [commands,List.replicate_succ,Replay.cost,Nat.mul_succ,Nat.add_comm (4*t)]
    rw [commands] at ih
    rw [ih]

theorem check_prefix (h : Match x y (n+4*t)) :
    safe t x=safe t y ∧ Match (go t x) (go t y) n := by
  rw [←time] at h
  exact transfer _ h

theorem permits (p : Machine) (t : Nat) :
    safe t (raw p)=true ↔ ∃ q, reach t p=some q := by
  induction t generalizing p with
  | zero => exact ⟨fun _ => ⟨p,rfl⟩,fun _ => rfl⟩
  | succ t ih =>
    rw [safe,commands,List.replicate_succ,legal,Bool.and_eq_true,Bool.not_eq_true',
      ←Bool.not_eq_true,bit,reach]
    by_cases s : stop p
    · simp [s]
    rw [if_neg s,←ih,word_step s]
    exact and_iff_right s

theorem endpoint (h : reach t p=some q) : raw q=go t (raw p) := by
  induction t generalizing p with
  | zero => rw [←Option.some.inj (show some p=some q from h)];rfl
  | succ t ih =>
    rw [reach] at h
    split at h
    · contradiction
    rename_i s
    rw [ih h,word_step s,go,go,commands,commands,List.replicate_succ,sequence]
    rfl

theorem abort (h : safe t (raw p)=false) :
    ∃ j<t, First (seed p) (4*j) := by
  induction t generalizing p with
  | zero => contradiction
  | succ t ih =>
    by_cases s : stop p
    · exact ⟨0,by omega,(Gap.refl _).report ((gate _).mpr s)⟩
    have z : safe t (raw (advance p))=false := by
      rw [safe,commands,List.replicate_succ,legal,
        show (raw p).testBit 0=false by simpa using mt (bit _).mp s] at h
      rw [word_step s]
      exact h
    obtain ⟨j,jt,a⟩ := ih z
    exact ⟨j+1,by omega,by rw [Nat.mul_succ,Nat.add_comm];exact (step s).completes a⟩

theorem canonical_end (e : valid p) (h : reach t p=some q) : valid q := by
  induction t generalizing p with
  | zero => rw [←Option.some.inj (show some p=some q from h)];exact e
  | succ t ih =>
    rw [reach] at h
    split at h
    · contradiction
    exact ih (closed e) h

theorem run_lift (a : safe t x=true) (k : Nat) :
    Gap (seed (k,x)) (4*t) (seed (k,go t x)) := by
  obtain ⟨q,h⟩ := (permits (0,x) t).mp a
  have v : seed (lift k q)=seed (k,go t x) := by
    change state 0 (packed (k+q.1) q.2)=state 0 (packed k (go t (raw (0,x))))
    rw [add_depth,←endpoint h];rfl
  rw [←v]
  exact travel (scale h k)

theorem earlier (b : go t (block x)%128≠50) :
    ∃ j<t, First (seed (0,x)) (4*j) := by
  have f : safe t x=false := by
    cases h : safe t x with
    | false => rfl
    | true =>
      obtain ⟨q,e⟩ := (permits (0,x) t).mp h
      have u : raw (lift 1 q)=go t (block x) := endpoint (scale e 1)
      have d := count (1+q.1) q.2 (i:=0) (by omega)
      exact False.elim (b (u ▸ d))
  exact abort f

theorem shallow (h : Tagged x false b) : x%128≠50 := by
  have d : ∀ i∈roots false,i%128≠50 := by decide +kernel
  have a := d _ h.ok
  change x%8192%128≠50 at a
  omega

theorem deeper (h : Tagged x true b) :
    x=block (x >>> 7) ∧ Tagged (x >>> 7) false (!b) := by
  have d : ∀ i∈roots true, i%128=50 ∧ i/128∈roots false := by decide +kernel
  obtain ⟨a,c⟩ := d _ h.ok
  change x%1048576%128=50 at a
  change x%1048576/128∈roots false at c
  refine ⟨by rw [block,Nat.shiftRight_eq_div_pow];omega,?_,?_⟩
  · change (x >>> 7)%8192∈roots false
    rwa [show (x >>> 7)%8192=x%1048576/128 by rw [Nat.shiftRight_eq_div_pow];omega]
  rw [←h.bit]
  simp [Banks.payload,Nat.testBit_shiftRight]

theorem unpacked (h : Tagged x m b) :
    ∃ y, x=packed m.toNat y ∧ Tagged y false (b ^^ m) := by
  cases m with
  | false => exact ⟨x,rfl,by simpa using h⟩
  | true => exact ⟨_,(deeper h).1,by simpa using (deeper h).2⟩

theorem stays (h : Tagged x m b) (k : Nat) : ¬alarm.eventually (seed (k,x)) :=
  silent h

end Rule30.Watched.Control.Edge
