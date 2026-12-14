import Rule30.QuickLibraryPulseAddress

/-!
A fixed program produces a physical selector, reads with that
selector, and uses the new control at a check. The monitor and the
same update operate on the rewritten memory every 33 ticks.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Cycle

def program (i : Nat) : Op :=
  if i%3=0 then .set false else if i%3=1 then .hold else .check

theorem periodic : Cyclic program 0 3 := by
  intro i _
  simp [program]

def write (w : Nat) := (Op.set false).next w
def use (w : Nat) := Op.hold.next (write w)
def turn (w : Nat) := Op.check.next (use w)
def state (w k : Nat) := word program w (3*k)

def address (w : Nat) := (write w).testBit 1

/-- The two possible answers according to the upper data. -/
def entry (w : Nat) (a : Bool) := sense (((write w >>> 2) <<< 1) ||| a.toNat)

def hit (w : Nat) := entry w (address w)=true

theorem lookup (w : Nat) : entry w (address w)=sense (write w >>> 1) := by
  have e : (((write w >>> 2) <<< 1) ||| (address w).toNat)=write w >>> 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    cases i with
    | zero =>
      change (false && _ || (address w).toNat.testBit 0)=address w
      cases address w <;> rfl
    | succ i =>
      have z : (address w).toNat.testBit (i+1)=false := by
        apply Nat.testBit_lt_two_pow
        have le := Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤i+1 by omega)
        cases address w <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
      simp [z,show 2+i=1+(i+1) by omega]
  rw [entry,e]

theorem readback (w : Nat) :
    (use w).testBit 0=(!entry w (address w)) := by
  rw [use,hold,lookup,write,set]
  rfl

theorem arms (k : Nat) : program (3*k)=.set false ∧
    program (3*k+1)=.hold ∧ program (3*k+2)=.check := by
  simp [program,show (3*k+1)%3=1 by omega,show (3*k+2)%3=2 by omega]

theorem first (w k : Nat) : word program w (3*k+1)=write (state w k) := by
  rw [word,(arms k).1]
  rfl

theorem second (w k : Nat) : word program w (3*k+2)=use (state w k) := by
  rw [word,first,(arms k).2.1]
  rfl

theorem next (w k : Nat) : state w (k+1)=turn (state w k) := by
  rw [state,show 3*(k+1)=3*k+2+1 by omega,word,second,(arms k).2.2]
  rfl

/-- The bit at site 1 at one issue is the selector for the subsequent
read. The next control is the complement of the selected answer. -/
theorem physical (w k : Nat) :
    let x := start program w
    let z := state w k
    run x (33*k+11) 0=false ∧
      run x (33*k+11) 1=address z ∧
      run x (33*k+22) 0=(!entry z (address z)) ∧
      (alarm.fires (run x (33*k+22)) ↔ hit z) := by
  dsimp only
  rw [show 33*k+11=11*(3*k+1) by omega,show 33*k+22=11*(3*k+2) by omega,report]
  have a := read program w (3*k+1) 0
  have b := read program w (3*k+1) 1
  have c := read program w (3*k+2) 0
  rw [first,write,set] at a
  rw [first] at b
  rw [second,readback] at c
  rw [(arms k).2.2,second,readback]
  exact ⟨a,b,c,by simp [hit]⟩

theorem report_iff (w t : Nat) :
    alarm.fires (run (start program w) t) ↔ ∃ k, t=33*k+22 ∧ hit (state w k) := by
  constructor
  · intro e
    obtain ⟨edge,cmd,_⟩ := (exact_time _ _ _).mp e
    have atCheck : (t/11)%3=2 := by
      unfold program at cmd
      split at cmd
      · contradiction
      split at cmd
      · contradiction
      omega
    have eq : t=33*(t/33)+22 := by omega
    refine ⟨t/33,eq,(physical _ _).2.2.2.mp ?_⟩
    rwa [←eq]
  rintro ⟨k,rfl,h⟩
  exact (physical _ _).2.2.2.mpr h

private theorem iterate (w k : Nat) : iterateSource turn w k=state w k := by
  have law (u n : Nat) : iterateSource turn u (n+1)=turn (iterateSource turn u n) := by
    induction n generalizing u with
    | zero => rfl
    | succ n ih => exact ih _
  induction k with
  | zero => rfl
  | succ k ih => rw [law,ih,next]

theorem correct (w : Nat) : Halts turn hit w ↔ alarm.eventually (start program w) := by
  constructor
  · rintro ⟨k,h⟩
    rw [iterate] at h
    exact ⟨_,(report_iff _ _).mpr ⟨k,rfl,h⟩⟩
  rintro ⟨t,e⟩
  obtain ⟨k,_,h⟩ := (report_iff _ _).mp e
  exact ⟨k,by rwa [iterate]⟩

def exampleInput : Bool → Bool → Bool → Nat
  | false,false,false => 14
  | false,false,true => 4
  | false,true,false => 0
  | false,true,true => 260
  | true,false,false => 7
  | true,false,true => 132
  | true,true,false => 38
  | true,true,true => 494

/-- All eight triples of the two table entries and their physical
address occur under the same recurring program. -/
theorem all_tables : ∀ u v a : Bool,
    let x := exampleInput u v a
    entry x false=u ∧ entry x true=v ∧ address x=a := by decide +kernel

/-- Changing only the polarity instruction puts the opposite
control on the same upper data. The next check writes opposite
values at site eleven and leaves every farther site identical. -/
theorem writeback (w : Nat) :
    let alternate := Op.check.next (write w)
    use w >>> 1=alternate >>> 1 ∧
    (use w).testBit 0=(!alternate.testBit 0) ∧
    (turn w).testBit 11=(!(Op.check.next alternate).testBit 11) ∧
    turn w >>> 12=Op.check.next alternate >>> 12 := by
  obtain ⟨a,b⟩ := polarity (write w)
  obtain ⟨u,v⟩ := writes .check .check a
  rw [b] at u
  have v' : ∀ a b c : Bool, (a ^^ b)=((!c) ^^ c) → a=(!b) := by decide
  exact ⟨a,b,v' _ _ _ u,v⟩

end Rule30.Quick.Seven.Library.Pulse.Cycle
