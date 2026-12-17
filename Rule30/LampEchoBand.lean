import Rule30.LampEchoWidth

/-!
Carry two invariants together. A strip at the eastern end of the
protected word agrees with the periodic tile. The entire prefix is
independent of what is placed beyond the original protected interval.
-/
namespace Rule30.Quick.LampEcho

open Seven (base)
open Seven.Jump (time select schedule)
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

def Band (n t x : Nat) :=
  ∀ i : Nat, offset n+t≤i → i<width n t → x.testBit i=base t (1+↑i)

variable {n t x y : Nat}

private theorem band (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat) :
    Band n 0 (LampRelay.load n g a b u) := by
  intro i lo hi
  have l := (begins n).1
  have s : ∀ f : Seven.Jump.Form, ∀ v w : Bool, Seven.Jump.mask f v w<2^23 :=
    by decide +kernel
  have z : (Seven.Jump.mask (select g) a b).testBit
      (1+↑i-↑(Seven.offset 60 n):Int).toNat=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (s _ _ _)
      (Nat.pow_le_pow_right (by decide) (by unfold Seven.offset;unfold offset at lo;omega)))
  rw [LampRelay.load,Seven.Jump.word_bit,if_pos (by omega),Seven.Jump.source,Seven.launch,
    Seven.signal,if_neg (by unfold Seven.offset;unfold offset at lo;omega),z,Bool.xor_false]

private theorem high (h : Band n t x) (l : t<span n)
    (e : width n t=width n (t+1)) : x.testBit (width n t-1)=true := by
  have z := wide (n:=n) (t:=t) (by omega)
  rw [h _ (by omega) (by omega),show 1+↑(width n t-1:Nat)=(↑(width n t):Int) by omega]
  exact (loss n t l).2.2 e

theorem Band.step (h : Band n t x) (l : t<span n) (c : Bool) :
    Band n (t+1) (Watched.tick c x) := by
  intro i a b
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=j+1 := ⟨i-1,by omega⟩
  have m := (loss n t l).1
  rw [Watched.tick_next,←Seven.evolve,Rule30.step,
    show (1:Int)+↑(j+1:Nat)-1=1+↑j by omega,
    show (1:Int)+↑(j+1:Nat)+1=1+↑(j+2:Nat) by omega,
    h j (by omega) (by omega),h (j+1) (by omega) (by omega)]
  by_cases k : j+2<width n t
  · rw [h _ (by omega) k]
  have e := (loss n t l).2.2 (by omega)
  rw [show 1+↑(j+1:Nat)=(↑(width n t):Int) by omega,e]
  simp [localRule]

theorem Band.copy (h : Band n t x) (p : Agree x y (width n t)) (l : t<span n) (c : Bool) :
    Agree (Watched.tick c x) (Watched.tick c y) (width n (t+1)) := by
  intro i b
  have m := (loss n t l).1
  by_cases u : i+1<width n t
  · cases i with
    | zero => rw [Watched.tick_zero,Watched.tick_zero,p _ (by omega),p _ (by omega)]
    | succ i =>
      rw [Watched.tick_next,Watched.tick_next,p _ (by omega),p _ (by omega),p _ (by omega)]
  have e := high h l (by omega)
  rw [show width n t-1=i by omega] at e
  cases i with
  | zero =>
    rw [Watched.tick_zero,Watched.tick_zero,←p _ (by omega),e]
    simp [localRule]
  | succ j =>
    rw [Watched.tick_next,Watched.tick_next,←p _ (by omega),←p _ (by omega),e]
    simp [localRule]

private theorem track (h : Band n 0 x) (p : Agree x y (width n 0)) (l : t≤span n) :
    Band n t (Decade.word x schedule t) ∧
      Agree (Decade.word x schedule t) (Decade.word y schedule t) (width n t) := by
  induction t with
  | zero => exact ⟨h,p⟩
  | succ t ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    exact ⟨a.step l _,a.copy b l _⟩

private theorem finish (h : Band n 0 x) (p : Agree x y (width n 0))
    (k : Nat) (l : span n≤k) (m : k≤time n) :
    Agree (Decade.word x schedule k) (Decade.word y schedule k) (width n (span n)+span n-k) := by
  induction k with
  | zero =>
    have e : span n=0 := by omega
    rw [e];exact p
  | succ k ih =>
    by_cases u : k+1=span n
    · rw [u,Nat.add_sub_cancel]
      exact (track h p (Nat.le_refl _)).2
    have v := ih (by omega) (by omega)
    have z := (leftOver n).1
    rw [show width n (span n)+span n-k=(width n (span n)+span n-(k+1))+1 by omega] at v
    exact v.tick _

theorem suffix (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat)
    (p : Agree (LampRelay.load n g a b u) y (time n+25)) :
    Agree (LampRelay.memory n g a b u) (LampRelay.route n y >>> LampRelay.station
      (LampRelay.choice g a b)) (965+13*n) := by
  have a₁ := (begins n).1
  have a₂ := leftOver n
  have h := finish (band n g a b u) (p.smaller a₁) (time n) a₂.2 (Nat.le_refl _)
  have v : Agree (LampRelay.route n (LampRelay.load n g a b u)) (LampRelay.route n y)
      (13+(965+13*n)) :=
    Decade.agree (t:=21) LampRelay.control (h.smaller (by omega))
  intro i l
  have k := LampRelay.limits (LampRelay.choice g a b)
  rw [LampRelay.memory,Nat.testBit_shiftRight,Nat.testBit_shiftRight,v _ (by omega)]

theorem independent (n : Nat) (g : Fin 16) (a b : Bool) (u v : Nat) :
    Agree (LampRelay.memory n g a b u) (LampRelay.memory n g a b v) (965+13*n) := by
  apply suffix n g a b u (y:=LampRelay.load n g a b v)
  intro i l
  rw [LampRelay.load,LampRelay.load,Seven.Jump.word_bit,Seven.Jump.word_bit,
    if_pos l,if_pos l]

end Rule30.Quick.LampEcho
