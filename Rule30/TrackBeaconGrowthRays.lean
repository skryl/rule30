import Rule30.TrackBeaconGrowth
import Rule30.RingTime

/-!
The gate at tick two also controls two unbounded sets of raw sites.
Each date is taken on the unchanged orbit. The fifth case is the
separate comparison in which the tick-two high is removed.
-/
namespace Rule30.TrackBeaconGrowth
open RingScan
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

abbrev Trial := Fin 5
def select (a b : Bool) : Trial := ⟨a.toNat+2*b.toNat,by cases a <;> cases b <;> decide⟩
def active (c : Trial) := decide (c.val=3)
def board (c : Trial) :=
  if c.val=4 then edited (run (seed true true) 2)
  else run (seed (c.val.testBit 0) (c.val.testBit 1)) 2

theorem real (a b : Bool) :
    board (select a b)=run (seed a b) 2 ∧ active (select a b)=(a && b) := by
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem gate_bit (c : Trial) : board c 4=active c := by
  revert c
  decide +kernel

theorem exact (c : Trial) : alarm.eventually (board c) ↔ active c=false := by
  by_cases d : c.val=3
  · have r : c=select true true := Fin.ext d
    rw [r,(real _ _).1,(real _ _).2]
    constructor
    · rintro ⟨t,f⟩
      rw [←run_add] at f
      exact (silent _ f).elim
    simp
  have h : ∀ k : Trial, k.val≠3 → run (board k) 6 (-1)=false ∧ run (board k) 6 0=false := by
    decide +kernel
  exact ⟨fun _ => decide_eq_false d,fun _ => ⟨6,(report _).mpr (h _ d)⟩⟩

def material (c : Trial) : Tape := fun i => board c (15-↑i)

def prefixBits (c : Trial) : Nat :=
  match c.val with
  | 0 => 0x511944667d24
  | 1 => 0x8ca23288cb24
  | 2 => 0x5119446511a4
  | 3 => 0x204081028fa4
  | _ => 0x5da5772397a4

def repeated (c : Trial) : Nat :=
  match c.val with
  | 0 | 2 => 0b01010001000110
  | 1 => 0b10001100101000
  | 3 => 0b00100000010000
  | _ => 0b01011101101001

def bank (c : Trial) : Tape := fun i =>
  if i<48 then (prefixBits c).testBit i else (repeated c).testBit ((i-48)%14)

theorem repeats (c : Trial) (n : Nat) : Repeats (steps (bank c) n) (48+2*n) 14 := by
  induction n with
  | zero =>
    intro i l
    rw [steps,bank,bank,if_neg (by omega),if_neg (by omega),
      show (i+14-48)%14=(i-48)%14 by omega]
  | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,steps];exact ih.push

private theorem tail (c : Trial) : Repeats (material c) 58 14 := by
  have w (a b : Bool) (j : Int) (u : j≤0) : seed a b (j-14)=seed a b j := by
    rw [seed,seed,if_pos u,if_pos (by omega),west,west,
      show (-(j-14)).toNat%7=(-j).toNat%7 by omega]
  have s (a b : Bool) (t : Nat) (j : Int) (u : j+↑t≤0) :
      run (seed a b) t (j-14)=run (seed a b) t j := by
    induction t generalizing j with
    | zero => exact w _ _ _ (by omega)
    | succ t ih =>
      rw [run,step,step,show j-14-1=j-1-14 by omega,show j-14+1=j+1-14 by omega,
        ih _ (by omega),ih _ (by omega),ih _ (by omega)]
  intro i h
  rw [material,material,board,show (15:Int)-↑(i+14:Nat)=15-↑i-14 by omega]
  split
  · rw [edited,edited,if_neg (by omega),if_neg (by omega)]
    exact s _ _ _ _ (by omega)
  exact s _ _ _ _ (by omega)

private theorem prefixCheck : ∀ c : Trial, ∀ i : Fin 72,
    steps (bank c) 5 i.val=material c i.val := by decide +kernel

theorem cycle (c : Trial) : steps (bank c) 5=material c := by
  funext i
  by_cases h : i<58
  · exact prefixCheck c ⟨i,by omega⟩
  let j := 58+(i-58)%14
  have m : j<72 ∧ 58≤j := by unfold j;omega
  have e : j+14*((i-58)/14)=i := by unfold j;omega
  rw [← e, (repeats c 5).multiple _ _ m.2,(tail c).multiple _ _ m.2]
  exact prefixCheck c ⟨j,m.1⟩

theorem ahead (c : Trial) (i : Int) (u : 15<i) : board c i=false := by
  have a (b d : Bool) (j : Int) (p : 13<j) : seed b d j=false := by
    rw [seed,if_neg (by omega)]
    have h : patch b d<2^13 := by cases b <;> cases d <;> decide
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
  have r (b d : Bool) : run (seed b d) 2 i=false := by
    have h := Cascade.ahead _ 13 (a b d) 2 (13+2-i) (by omega)
    rwa [Cascade.frame,show 13+↑(2:Nat)-(13+2-i)=i by omega] at h
  rw [board]
  split
  · rw [edited,if_neg (by omega),r]
  exact r _ _

theorem observed (c : Trial) (t : Nat) (j : Int) :
    run (row (material c)) t j=run (board c) t (15+j) := by
  induction t generalizing j with
  | zero =>
    rw [run,run,row]
    split
    · exact (ahead c _ (by omega)).symm
    rw [material,show 15-↑(-j).toNat=(15+j:Int) by omega]
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih]
    congr 2 <;> omega

def lag (y : Bool) := if y then 5 else 4
def sample (c : Trial) (y : Bool) (d i : Nat) :=
  run (board c) (date d (lag y)) (15+↑(date d (lag y))-↑i)

theorem physical (c : Trial) (y : Bool) (d i : Nat) (a : 5≤d) (e : i<d) :
    sample c y d i=(if y then bank c else push (bank c)) i := by
  have f := observe (material c) d (lag y) i (by cases y <;> unfold lag <;> simp <;> omega) e
  rw [atTime,Cascade.frame,observed,Int.zero_add,← Int.add_sub_assoc,←cycle] at f
  unfold sample
  rw [f]
  cases y
  · rw [show steps (bank c) 5=steps (push (bank c)) 4 from steps_add (bank c) 1 4,
      show lag false=4 from rfl,reverse_cancel]
    rfl
  rw [show lag true=5 from rfl,reverse_cancel]
  rfl

end Rule30.TrackBeaconGrowth
