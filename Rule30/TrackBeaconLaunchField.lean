import Rule30.TrackBeaconLaunch

/-!
A finite patch with literal operand sites 5 and 9. On input 11 the
moving edge enters the already certified feedback invariant by tick 6.
The fifth comparison changes only the first Y record's high at tick 7.
-/
namespace Rule30.TrackBeaconLaunch
open TrackBeaconGrowth (band west Ready Trial select active)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

def patch (a b : Bool) := 33+16*a.toNat+256*b.toNat
def seed (a b : Bool) (i : Int) :=
  if i≤0 then west 0 (-i).toNat else (patch a b).testBit (i-1).toNat

def code : Encoding where
  left := ⟨[true,false,true,true,true,true,true],by decide⟩
  right := ⟨[false],by decide⟩
  start _ := 1
  data w := List.ofFn fun i : Fin 13 =>
    (patch (w[0]?.getD false) (w[1]?.getD false)).testBit i.val

theorem install (a b : Bool) : code.row [a,b]=seed a b := by
  funext i
  by_cases e : i≤0
  · simp only [Encoding.row,code,if_pos (show i<1 by omega),seed,if_pos e,
      show (1:Int)-i-1= -i by omega]
    suffices ∀ n : Nat, Period.read ⟨[true,false,true,true,true,true,true],by decide⟩ n=west 0 n
      from this _
    intro n
    rw [Period.read,west]
    exact (show ∀ j : Fin 7,[true,false,true,true,true,true,true].get j=(band 0).testBit j.val
      by decide +kernel) ⟨n%7,by omega⟩
  simp only [Encoding.row,code,if_neg (show ¬i<1 by omega),seed,if_neg e]
  split
  · rw [List.get_eq_getElem,List.getElem_ofFn]; rfl
  next h =>
    rw [List.length_ofFn] at h
    have r : patch a b<2^13 := by cases a <;> cases b <;> decide
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le r (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [Period.read]


theorem aheadSeed (a b : Bool) (j : Int) (h : 13<j) : seed a b j=false := by
  rw [seed,if_neg (by omega)]
  have l : patch a b<2^13 := by cases a <;> cases b <;> decide
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) (by omega)))

theorem periodic (a b : Bool) (t : Nat) (j : Int) (l : j+↑t≤0) (d : Int) (p : 0≤d)
    (m : d%7=0) : run (seed a b) t (j-d)=run (seed a b) t j := by
  induction t generalizing j with
  | zero =>
    rw [run,seed,seed,if_pos (by omega),if_pos (by omega),west,west,
      show (-(j-d)).toNat%7=(-j).toNat%7 by omega]
  | succ t ih =>
    rw [run,step,step,show j-d-1=j-1-d by omega,show j-d+1=j+1-d by omega,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

def sampleAt (x : Row) (t : Nat) (j : Int) := Carrier.sample x t (j+↑t)

theorem sample_eq (x : Row) (t : Nat) (j : Int) : sampleAt x t j=run x t j := by
  rw [sampleAt,Carrier.sample_eq,Carrier.ray,Int.add_sub_cancel]

theorem lock : Ready (run (seed true true) 6) 6 := by
  have t : ∀ i : Fin 13, sampleAt (seed true true) 6 (-↑i.val)=west 6 i.val ∧
      sampleAt (seed true true) 6 (1+↑i.val)=(429:Nat).testBit i.val := by decide +kernel
  refine ⟨?_,429,by decide,fun j h => (sample_eq _ _ _).symm.trans (t ⟨j,h⟩).2⟩
  intro j
  by_cases l : j<13
  · exact (sample_eq _ _ _).symm.trans (t ⟨j,l⟩).1
  let i := 6+(j-6)%7
  have r : 6≤i ∧ i<13 ∧ i%7=j%7 := by unfold i;omega
  have e := periodic true true 6 (-↑i) (by omega) (↑j-↑i) (by omega) (by omega)
  rw [show -↑i-(↑j-↑i)=(-↑j:Int) by omega] at e
  rw [e,← sample_eq,(t ⟨i,r.2.1⟩).1]
  exact congrArg (band 6).testBit r.2.2

theorem perpetual (n : Nat) : Ready (run (seed true true) (6+n)) (6+n) := by
  induction n with
  | zero => exact lock
  | succ n ih => exact ih.next

theorem steady (t n : Nat) (h : n<2) :
    run (seed true true) t (-↑n)=west t n := by
  by_cases l : t<6
  · have a : ∀ i : Fin 6, ∀ j : Fin 2,
        sampleAt (seed true true) i.val (-↑j.val)=west i.val j.val := by decide +kernel
    exact (sample_eq _ _ _).symm.trans (a ⟨t,l⟩ ⟨n,h⟩)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  exact (perpetual k).1 n

def left (c : Trial) := c.val.testBit 0
def right (c : Trial) := c.val.testBit 1 || decide (c.val=4)
def phase (c : Trial) := left c == right c
def board (c : Trial) (j : Int) :=
  if c.val=4 ∧ j=6 then false
  else sampleAt (seed (left c || decide (c.val=4)) (right c)) 7 j

theorem real (a b : Bool) : board (select a b)=run (seed a b) 7 ∧
    left (select a b)=a ∧ right (select a b)=b ∧ active (select a b)=(a && b) := by
  have u : (select a b).val≠4 := by cases a <;> cases b <;> decide
  refine ⟨?_,?_⟩
  · funext j
    rw [board,if_neg (fun t => u t.1),sample_eq]
    cases a <;> cases b <;> rfl
  cases a <;> cases b <;> exact ⟨rfl,rfl,rfl⟩

theorem edit (j : Int) : board 4 j=if j=6 then false else board (select true true) j := by
  rw [board]
  by_cases h : j=6
  · rw [if_pos ⟨rfl,h⟩,if_pos h]
  rw [if_neg (fun e => h e.2),if_neg h,board,if_neg (fun e => h e.2)]
  rfl

theorem entry_bits (c : Trial) : board c 3=true ∧ board c 6=left c ∧ board c 8=right c ∧
    board c 14=right c ∧ board c 15=right c ∧ board c 16=right c := by
  revert c
  decide +kernel

theorem ahead (c : Trial) (i : Int) (u : 20<i) : board c i=false := by
  rw [board,if_neg (by omega),sample_eq]
  have h := Cascade.ahead _ 13 (aheadSeed (left c || decide (c.val=4)) (right c)) 7
    (13+7-i) (by omega)
  rwa [Cascade.frame,show 13+↑(7:Nat)-(13+7-i)=i by omega] at h

end Rule30.TrackBeaconLaunch
