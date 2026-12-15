import Rule30.TwoSixValveMuxTiming

/-!
The Boolean input stream determines which candidate times enter
the line. Stage j asks for site j only when its incoming bit is
true. Blank places pass a bit without a read.
-/
namespace Rule30.Two.Six.Valve.Mux
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)

abbrev Channels := Nat → Tape

def requests (x : Channels) (r start : Tape) : Nat → Nat → Bool
  | 0, t => start t
  | j+1, t =>
    if hold j≤t then
      let u := t-hold j
      if requests x r start j u then x u j == r j else false
    else false

def emit (x : Channels) (r start : Tape) (i t : Nat) :=
  if pad i≤t then requests x r start i (t-pad i) else false

def physical (s : Board) (b : Nat) : Channels := fun t => Pipe.input s (b+t)

variable {s : Board} {x y : Channels} {r start : Tape} {i j t b a : Nat}

theorem silent (l : t<slot i) : requests x r start i t=false := by
  induction i generalizing t with
  | zero => exact False.elim (Nat.not_lt_zero t l)
  | succ i ih =>
    rw [requests]
    split
    · have := delay i
      dsimp only
      rw [ih (by omega)]
      rfl
    rfl

theorem passes (s : Board) (r start : Tape) (b i k : Nat) :
    requests (physical s b) r start i (k+slot i)=true ↔
    start k=true ∧ Locked s r i (b+k) := by
  induction i with
  | zero => exact ⟨fun g => ⟨g,fun _ l => by omega⟩,fun g => g.1⟩
  | succ i ih =>
    rw [requests,←delay,←Nat.add_assoc,if_pos (by omega),Nat.add_sub_cancel]
    change (if requests (physical s b) r start i (k+slot i) then
      Pipe.input s (b+(k+slot i)) i == r i else false)=true ↔ _
    rw [←Nat.add_assoc b]
    rw [show ∀ p q : Bool, (if p then q else false) = true ↔ p=true ∧ q=true by decide,ih,beq_iff_eq]
    constructor
    · rintro ⟨⟨h,g⟩,t⟩
      refine ⟨h,?_⟩
      intro j l
      by_cases v : j=i
      · subst j;exact t
      exact g _ (by omega)
    exact fun g => ⟨⟨g.1,fun j l => g.2 j (by omega)⟩,g.2 _ (by omega)⟩

theorem cold (l : t<i) : emit x r start i t=false := by
  rw [emit]
  split
  · apply silent;unfold pad at *;omega
  rfl

theorem sent (s : Board) (r start : Tape) (b i k : Nat) :
    emit (physical s b) r start i (k+i)=true ↔
    start k=true ∧ Locked s r i (b+k) := by
  have e := fits i
  rw [emit,if_pos (by unfold pad;omega),show k+i-pad i=k+slot i by unfold pad;omega,passes]

theorem due (h : Calibrated s) (g : Locked s r i a) (b' : a≤b) (l : j≤i)
    (p : requests (physical s b) r start j t=true) :
    ∃ k, b+t=a+(k+slot j) ∧ 2^j ∣ k := by
  have f : slot j≤t := by
    by_cases u : t<slot j
    · exact False.elim (Bool.noConfusion (p.symm.trans (silent u)))
    omega
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show a≤b+(t-slot j) by omega)
  rw [←Nat.sub_add_cancel f,passes,e] at p
  exact ⟨k,by omega,(aligned h (i:=j) (fun v d => g v (by omega)) k).mp p.2⟩

theorem one (h : Calibrated s) (g : Locked s r i a) (b' : a≤b)
    {k : Nat} (u : 2≤j) (v : 2≤k) (l : j≤i) (m : k≤i) (f : side j=side k)
    (p : requests (physical s b) r start j t=true)
    (q : requests (physical s b) r start k t=true) : j=k := by
  obtain ⟨d,e,x⟩ := due h g b' l p
  obtain ⟨n,w,y⟩ := due h g b' m q
  rcases Nat.lt_trichotomy j k with z|z|z
  · exact False.elim (exclusive u z f (by omega) x y)
  · exact z
  exact False.elim (exclusive v z f.symm (by omega) y x)

end Rule30.Two.Six.Valve.Mux
