import Rule30.Quad.HiddenTape

/-!
Adaptive light-cone certificates. Over t ticks the n−2t leading
sites are immediate. To keep k more, it suffices to check the final
2t known sites against all k-bit continuations. Only these small
suffix checks depend on the proposed schedule.
-/
namespace Rule30.Quad.Glider
open Packet Plan.Packed Ruler

variable {n m a b k t : Nat} {j : Int} {x : Row}

theorem after (h : Has x j n a) (t : Nat) (fits : m+2*t≤n) :
    Has (frame x t) j m (evolve a t) := by
  intro i hi
  rw [frame,show j+↑i+↑t=j+↑t+↑i by omega]
  exact h.after t fits i hi

private theorem shift (a r t : Nat) : evolve (a >>> r) t=evolve a t >>> r := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    have tick : update 1 (a >>> r)=update 1 a >>> r := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [update,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]
      congr 3 <;> omega
    rw [evolve,tick,ih,evolve]

def allTails (u t k : Nat) : Nat → Bool
  | 0 => true
  | v+1 => agree k (evolve (join 1 (2*t) u v) t) (evolve u t) && allTails u t k v

theorem tails_ok {v u : Nat} (h : allTails u t k v=true) (lt : b<v) :
    agree k (evolve (join 1 (2*t) u b) t) (evolve u t)=true := by
  induction v with
  | zero => omega
  | succ v ih =>
    rw [allTails,Bool.and_eq_true] at h
    by_cases e : b=v
    · rw [e];exact h.1
    exact ih h.2 (by omega)

def safe (n a t k : Nat) :=
  decide (2*t≤n) && allTails ((a &&& ones n) >>> (n-2*t)) t k (2^k)

theorem extend (h : Has x j n a) (ok : safe n a t k=true) :
    Has (frame x t) j (n-2*t+k) (evolve (a &&& ones n) t) := by
  rw [safe,Bool.and_eq_true,decide_eq_true_eq] at ok
  have clipped : Has x j n (a &&& ones n) := by
    intro i hi
    simp [Nat.testBit_and,hi,h i hi]
  let r := n-2*t
  let u := (a &&& ones n) >>> r
  have tail : Has x (j+↑r) (2*t) u := by
    intro i hi
    rw [show u=(a &&& ones n) >>> r from rfl,Nat.testBit_shiftRight,
      clipped _ (by unfold r;omega)]
    congr 1;omega
  let more (i : Nat) := x (j+↑r+↑(2*t:Nat)+↑i)
  have extra : Has x (j+↑r+↑(2*t:Nat)) k (pack more k) := by
    intro i hi
    simp [pack_bit,hi,more]
  have e := tails_ok ok.2 (pack_lt more k)
  have right := (after (tail.append extra) t (m:=k) (by omega)).replace (Nat.le_refl _) e
  intro i hi
  by_cases small : i<r
  · exact after clipped t (m:=r) (by unfold r;omega) i small
  have z := right (i-r) (by unfold r at *;omega)
  unfold r at z
  rw [shift,Nat.testBit_shiftRight,show n-2*t+(i-(n-2*t))=i by unfold r at *;omega] at z
  rw [z];congr 1;unfold r at *;omega

/-- The first two rays of the undisturbed bank, with their two
time phases identified. -/
def rail (p : Nat) := evolve (Hidden.code false) (p%46) &&& 3

def Quiet (x : Row) (j : Int) (p t : Nat) :=
  ∀ s<t,Has (frame x s) j 2 (rail (p+s))

def Clock (x : Row) (j : Int) (p : Nat) :=
  ∀ s : Nat,Has (frame x s) j 2 (rail (p+s))

variable {p r : Nat}

theorem Quiet.append (h : Quiet x j p t) (a : Quiet (frame x t) j (p+t) r) :
    Quiet x j p (t+r) := by
  intro s hs
  by_cases lt : s<t
  · exact h _ lt
  rw [show s=t+(s-t) by omega,add,←Nat.add_assoc]
  exact a _ (by omega)

def steady (a p : Nat) : Nat → Bool
  | 0 => true
  | t+1 => agree 2 a (rail p) && steady (update 1 a) (p+1) t

theorem trace {s : Nat} (h : steady a p t=true) (lt : s<t) :
    agree 2 (evolve a s) (rail (p+s))=true := by
  induction s generalizing t p a with
  | zero =>
    cases t with
    | zero => omega
    | succ t =>
      rw [steady,Bool.and_eq_true] at h
      exact h.1
  | succ s ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [steady,Bool.and_eq_true] at h
      rw [evolve,show p+(s+1)=p+1+s by omega]
      exact ih h.2 (by omega)

theorem quiet (h : Has x j n a) (fits : 2*t≤n) (good : steady a p t=true) :
    Quiet x j p t := by
  intro s hs
  exact (after h s (m:=2) (by omega)).replace (Nat.le_refl _) (trace good hs)

abbrev Hops := List (Nat × Nat)

def ticks : Hops → Nat
  | [] => 0
  | (t,_)::r => t+ticks r

def verify (m b : Nat) (p n a : Nat) : Hops → Bool
  | [] => decide (m≤n) && agree m a b
  | (t,k)::r =>
    safe n a t k && steady a p t &&
      verify m b (p+t) (n-2*t+k) (evolve (a &&& ones n) t) r

theorem verified {r : Hops} (h : Has x j n a) (ok : verify m b p n a r=true) :
    Quiet x j p (ticks r) ∧ Has (frame x (ticks r)) j m b := by
  induction r generalizing p n a x with
  | nil =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ticks,origin]
    exact ⟨fun _ lt => by omega,h.replace ok.1 ok.2⟩
  | cons e r ih =>
    rcases e with ⟨t,k⟩
    rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ok
    have next := ih (extend h ok.1.1) ok.2
    have fit : 2*t≤n := by
      have c := ok.1.1
      rw [safe,Bool.and_eq_true,decide_eq_true_eq] at c
      exact c.1
    rw [ticks,add]
    exact ⟨(quiet h fit ok.1.2).append next.1,next.2⟩

end Rule30.Quad.Glider
