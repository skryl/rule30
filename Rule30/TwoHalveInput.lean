import Rule30.TwoHalveMachine

/-!
A single binary encoding, one detector, and a non-eventually-periodic
unary halting set. Input length fixes every pass width, the ruler, the
number of passes, the support bound and both periodic tails. Only the
repeated data train uses the number of ones.
-/
namespace Rule30.Two.Halve
open Double.Live

def load (v : List Bool) := board v.length (v.count true) 0

def encoder := encoding load

def input (m n : Nat) := List.replicate n true ++ List.replicate (m-n) false

def start (n : Nat) : Config PC := ⟨.test false true false,n,0⟩

def power (n : Nat) := ∃ k : Nat, n=2^k

variable {m n : Nat}

theorem input_load (b : n≤m) : load (input m n)=board m n 0 := by
  simp [load,input,List.count_replicate,show n+(m-n)=m by omega]

theorem prepare (b : n≤m) :
    encoder.row (input m n)=seed (ruler m) (data m n) 0 := by
  rw [encoder,encoded,input_load b];rfl

theorem fixed_size (b : n≤m) :
    encoder.start (input m n)= -↑(1+256*size m : Nat) ∧
    (encoder.data (input m n)).length=3+256*size m := by
  change (-(↑(load (input m n)).radius : Int))=_ ∧ (load (input m n)).patch.length=_
  rw [input_load b,Job.size]
  simp [Job.radius,board]
  omega

theorem initial {z : Row} (h : Ready m n z) (b : n≤m) :
    simulation.Rel (start n) z := by
  have a : At m n 0 n (used 0 false) z :=
    ⟨h,b,Nat.zero_le _,by simp [used]⟩
  exact Rel.test a

theorem prepared (b : n≤m) : simulation.Rel (start n) (encoder.row (input m n)) := by
  rw [prepare b]
  exact initial (fits_seed _ _ _) b

theorem correct (b : n≤m) : Halts (step program) (stopped program) (start n) ↔
    alarm.eventually (encoder.row (input m n)) := simulation.correct (prepared b)

theorem at_tick (b : n≤m) (t : Nat) :
    alarm.fires (run (encoder.row (input m n)) t) ↔
      ∃ k, n=2^k ∧ t=tick m k n+59 := by
  rw [prepare b]
  exact event (fits_seed _ _ _) b t

theorem accepts (b : n≤m) : alarm.eventually (encoder.row (input m n)) ↔ power n := by
  constructor
  · rintro ⟨t,d⟩
    obtain ⟨k,a,_⟩ := (at_tick b _).mp d
    exact ⟨k,a⟩
  rintro ⟨k,a⟩
  exact ⟨_,(at_tick b _).mpr ⟨k,a,rfl⟩⟩

theorem classification (n : Nat) :
    Halts (step program) (stopped program) (start n) ↔ power n :=
  (correct (Nat.le_refl n)).trans (accepts (Nat.le_refl n))

theorem accepts_binary (v : List Bool) :
    alarm.eventually (encoder.row v) ↔ power (v.count true) := by
  have a : Ready v.length (v.count true) (encoder.row v) := by
    rw [encoder,encoded]
    exact fits_seed _ _ _
  exact ((simulation.correct (initial a List.count_le_length)).symm.trans
    (classification _))

/-- Beyond any proposed threshold and for any positive proposed period,
find a firing input and the silent input one period later. Both rows
can even be installed using the same ruler and the same finite width. -/
theorem separation (threshold p : Nat) (l : 0<p) :
    ∃ n, threshold≤n ∧ alarm.eventually (encoder.row (input (n+p) n)) ∧
      ¬alarm.eventually (encoder.row (input (n+p) (n+p))) := by
  let k := threshold+p
  have h : threshold+p<2^k := Nat.lt_two_pow_self
  refine ⟨2^k,by omega,(accepts (Nat.le_add_right _ _)).mpr ⟨k,rfl⟩,?_⟩
  intro a
  obtain ⟨r,e⟩ := (accepts (Nat.le_refl _)).mp a
  by_cases b : r≤k
  · have := Nat.pow_le_pow_right (by decide : 0<2) b
    omega
  have u := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤r by omega)
  rw [Nat.pow_succ] at u
  omega

theorem nonperiodic (threshold p : Nat) (l : 0<p) :
    ∃ n, threshold≤n ∧ Halts (step program) (stopped program) (start n) ∧
      ¬Halts (step program) (stopped program) (start (n+p)) := by
  obtain ⟨n,h,a,b⟩ := separation threshold p l
  exact ⟨n,h,(correct (Nat.le_add_right _ _)).mpr a,fun e => b ((correct (Nat.le_refl _)).mp e)⟩

end Rule30.Two.Halve
