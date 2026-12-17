import Rule30.LampCrossResult

/-!
A fixed span of 560 ticks contains a complete transaction, including
the next instruction, on every ready row. The comparison uses the
first announcement and changes at most the one receiving cell.
-/
namespace Rule30.Quick.LampCross
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

def scan : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => if event x then 0 else 1+scan n (Quick.next x)

/-- Let one full pass elapse first. This places each comparison strictly
behind every moving copy of the initial word. -/
def index (x : Nat) := 1+scan 65 (Quick.next x)
def base (x : Nat) := word x (index x)
def time (x : Nat) := pick (base x)
def polarity (x : Nat) := mark (Quick.next (base x))
def arrivalTick (x : Nat) := 8*index x+(time x+1)

def joined (x : Nat) (b : Bool) :=
  post (sweep (base x) (time x)) (time x) false b
def block (x : Nat) (b : Bool) := word (joined x b) (69-index x)

/-- Apply an optional single flip at the announced receiving site.
All other ticks have exactly the ordinary update. -/
def copy (u : Row) (n : Nat) (b : Bool) := run (flip (run u n) 7 b) (560-n)

variable {x n : Nat}

private theorem scans (p : ∃ i≤n, event (word x i)=true) :
    scan n x≤n ∧ event (word x (scan n x))=true ∧
      ∀ i<scan n x, event (word x i)=false := by
  induction n generalizing x with
  | zero =>
    obtain ⟨i,l,e⟩ := p
    rw [show i=0 by omega] at e
    exact ⟨Nat.le_refl _,e,by intro i l;unfold scan at l;omega⟩
  | succ n ih =>
    rw [scan]
    split
    · next h => exact ⟨by omega,h,by omega⟩
    next h =>
      have g : event x=false := Bool.eq_false_iff.mpr h
      have a : ∃ i≤n, event (word (Quick.next x) i)=true := by
        obtain ⟨i,l,e⟩ := p
        cases i with
        | zero => exact False.elim (h e)
        | succ i =>
          rw [Nat.add_comm,word_add] at e
          exact ⟨i,by omega,e⟩
      obtain ⟨r,k,q⟩ := ih a
      rw [word_add]
      refine ⟨by omega,k,?_⟩
      intro i l
      cases i with
      | zero => exact g
      | succ i =>
        rw [Nat.add_comm,word_add]
        exact q i (by omega)

theorem bound (h : Ready x) : index x≤66 ∧ event (base x)=true := by
  have k := scans (first h.next)
  rw [base,index,word_add]
  exact ⟨by omega,k.2.1⟩

theorem nextTurn (h : Ready x) : Turn (run (row x) (8*index x)) (time x) (polarity x) := by
  rw [h.round]
  exact chosen (h.stable _) (bound h).2

theorem earliest (h : Ready x) (r : 8≤n) (l : n<8*index x) : ¬enabled (run (row x) n) := by
  rintro ⟨t,q,e⟩
  have k := (phase h e).2.1
  have a := (scans (first h.next)).2.2 (n/8-1) (by unfold index at l;omega)
  rw [show n/8=1+(n/8-1) by omega,word_add] at k
  exact Bool.noConfusion (a.symm.trans k)

theorem within (h : Ready x) : 10≤arrivalTick x ∧ arrivalTick x≤534 ∧
    arrivalTick x<8*index x+7 ∧ 8*index x+25≤553 := by
  have l := (bound h).1
  have k : 1≤time x ∧ time x≤5 := range _
  have e : 1≤index x := by unfold index;omega
  unfold arrivalTick
  omega

theorem resume (h : Ready x) (b : Bool) :
    let v := evaluate (row (base x)) (time x) false b
    step v=row (joined x b) ∧ Pace.Active (joined x b) ∧
      LampTwice.Output v ((polarity x ^^ b)=true) := by
  have e := picked (bound h).2
  simp only [qualifies,Bool.and_eq_true] at e
  have c : test (sweep (base x) (time x)) (time x) (polarity x) false b=true := by
    cases b
    · exact e.1.1.1.2
    exact e.1.1.2
  have u := output (h.stable (index x)) (range (base x)).2 c
  rwa [Bool.xor_false] at u

theorem stays (h : Ready x) (b : Bool) : Ready (block x b) := (resume h b).2.1.1.stable _

theorem physical (h : Ready x) (b : Bool) :
    copy (row x) (arrivalTick x) b=row (block x b) := by
  have k := (bound h).1
  have l : time x≤5 := (range _).2
  have w := resume h b
  rw [copy,arrivalTick,run_add,h.round,show 560-(8*index x+(time x+1))=
    (6-time x+1)+8*(69-index x) by omega,run_add]
  change run (step (evaluate (row (base x)) (time x) false b)) _=_
  rw [w.1,w.2.1.1.round]
  rfl

theorem untouched (h : Ready x) : row (block x false)=run (row x) 560 := by
  rw [←physical h,copy]
  change run (run (row x) (arrivalTick x)) (560-arrivalTick x)=_
  rw [←run_add,show arrivalTick x+(560-arrivalTick x)=560 from
    Nat.add_sub_of_le (Nat.le_trans (within h).2.1 (by decide))]

end Rule30.Quick.LampCross
