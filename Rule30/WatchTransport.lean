import Rule30.WatchTwelve

/-!
The block 1992 is transparent to each silent three-tick pass.
If the final word can run silently for r passes, inserting any
number of these twelve-cell blocks preserves the full computation.
-/
namespace Rule30.Watched.Control.Twelve

open Store
open Store.Replay (legal)

def block (x : Nat) := 1992+4096*x

def pack : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => block (pack n x)

def commands (r : Nat) := List.replicate r 2
def go (r x : Nat) := feed (plan (commands r)) x
def safe (r x : Nat) := legal (commands r) x

theorem combine (n k x : Nat) : pack (n+k) x=pack n (pack k x) := by
  induction n with
  | zero => rw [Nat.zero_add,pack]
  | succ n ih => rw [Nat.succ_add,pack,ih,pack]

theorem extract (n x : Nat) : pack n x >>> (12*n)=x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (12*n),Nat.shiftRight_add,pack,
      show block (pack n x) >>> 12=pack n x by rw [block,Nat.shiftRight_eq_div_pow];omega,ih]

theorem count (n x : Nat) {i : Nat} (h : i<n) :
    (pack n x >>> (12*i))%4096=1992 := by
  rw [show n=i+(n-i-1+1) by omega,combine,extract,pack,block];omega

theorem blank (x : Nat) : (block x).testBit 0=false :=
  Match.same (n:=12) (y:=1992) (by unfold block;omega) _ (by decide)

private theorem drop (x : Nat) (c : Bool) :
    tick c x >>> 12=tick (x.testBit 11) (x >>> 12) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_shiftRight,tick_next x _ 11,tick_zero,Nat.testBit_shiftRight,
      Nat.testBit_shiftRight]
  | succ i =>
    rw [Nat.testBit_shiftRight,show 12+(i+1)=12+i+1 by omega,tick_next,tick_next (x >>> 12)]
    simp only [Nat.testBit_shiftRight,Nat.add_assoc]

theorem shield {x : Nat} (e : x.testBit 0=false) :
    act 2 (block x)=block (act 2 x) := by
  have z : ∀ k : Fin 4, let u := 1992+8192*k.val
      u.testBit 11=false ∧ (tick false u).testBit 11=true ∧
      (tick true (tick false u)).testBit 11=true ∧ act 2 u%2^12=1992 := by decide +kernel
  obtain ⟨a,b,c,d⟩ := z ⟨x/2%4,by omega⟩
  have f : x%2=0 := by
    have r : (x%2).testBit 0=false := (initial x 1 0 (by decide)).symm.trans e
    apply Classical.byContradiction
    intro h
    rw [show x%2=1 by omega] at r
    contradiction
  have t : Match (block x) (1992+8192*(x/2%4)) 15 := by
    rw [show 1992+8192*(x/2%4)=block x%2^15 by unfold block;omega]
    exact initial _ _
  have s := t.tick false
  have r := s.tick true
  have u : act 2 (block x) >>> 12=act 2 x := by
    change tick true (tick true (tick false (block x))) >>> 12=_
    rw [drop,drop,drop,show block x >>> 12=x by rw [block,Nat.shiftRight_eq_div_pow];omega,
      (t _ (by decide)).trans a,(s _ (by decide)).trans b,(r _ (by decide)).trans c]
    rfl
  rw [Nat.shiftRight_eq_div_pow] at u
  have v := Nat.mod_add_div (act 2 (block x)) (2^12)
  rw [u,(act_match (n:=12) 2 t).clip,d] at v
  exact v.symm

theorem carry {x : Nat} (h : x.testBit 0=false) (k : Nat) :
    (pack k x).testBit 0=false ∧ act 2 (pack k x)=pack k (act 2 x) := by
  induction k with
  | zero => exact ⟨h,rfl⟩
  | succ k ih =>
    rw [pack,shield ih.1,ih.2,pack]
    exact ⟨blank _,rfl⟩

theorem time (r : Nat) : (plan (commands r)).length=3*r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [commands,List.replicate_succ,Replay.cost,Nat.mul_succ,Nat.add_comm (3*r)]
    rw [commands] at ih
    rw [ih]

theorem next {r x : Nat} (a : safe (r+1) x=true) :
    x.testBit 0=false ∧ safe r (act 2 x)=true := by
  rw [safe,commands,List.replicate_succ,legal,Bool.and_eq_true,Bool.not_eq_true'] at a
  exact a

theorem go_next (r x : Nat) : go (r+1) x=go r (act 2 x) := by
  rw [go,commands,List.replicate_succ,sequence];rfl

theorem through {r x : Nat} (a : safe r x=true) (k : Nat) :
    safe r (pack k x)=true ∧ go r (pack k x)=pack k (go r x) := by
  induction r generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ r ih =>
    obtain ⟨e,f⟩ := next a
    obtain ⟨b,c⟩ := carry e k
    rw [go_next,c,go_next,safe,commands,List.replicate_succ,legal,b,c]
    exact ih f

theorem follow {r x : Nat} (a : safe r x=true) :
    Gap (state 0 x) (3*r) (state 0 (go r x)) := by
  induction r generalizing x with
  | zero => exact Gap.refl _
  | succ r ih =>
    obtain ⟨e,f⟩ := next a
    rw [Nat.mul_succ,Nat.add_comm,go_next]
    exact (pulse e).trans (ih f)

end Rule30.Watched.Control.Twelve
