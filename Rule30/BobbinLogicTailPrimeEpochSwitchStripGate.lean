import Rule30.BobbinLogicTailPrimeEpochSwitchStripPhysical

/-! An eleven-bit initializer. The first ten bits satisfy the existing
inverse Gate certificate. The extra zero excludes every future Gate.
The same live word therefore cannot occur twice, even on runs starting
from different payloads. -/
namespace Rule30.WriteChain.Strip
open Coupler.Stripe (Gate rewind)
open Center.Reverse (word)

def load (v : Word) : Word :=
  true::false::false::false::true::true::true::true::false::false::false::(v++[true])

theorem loaded (v : Word) : normal (load v) := by rfl

theorem ended (v : Word) : Final true (load v) := by
  suffices g : ∀u,Final u (v++[true]) from g false
  induction v with
  | nil => intro u;rfl
  | cons b v ih => intro u;exact ih b

theorem payload {v w : Word} (h : load v=load w) : v=w := by
  simpa [load] using h

def packed (v : Word) (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (atBit v j).toNat + 2*packed v (j+1) n

private theorem bits {x : Row} {i : Nat} {v : Word} (h : Paint x i v) (j n : Nat) :
    word x (2*↑i+1+↑j) n=packed v j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [word,packed,h.2,show (2:Int)*↑i+1+↑j+1=2*↑i+1+↑(j+1:Nat) by omega,ih]

theorem firstTen (w : Word) : word (seed w) 1 10=packed w 0 10 := by
  have g := bits (started w) 0 10
  rw [show (2:Int)*↑(0:Nat)+1+↑(0:Nat)=1 by omega] at g
  exact g

/-- Either of the short Gate words can be used. One forced low at
the next tick prevents any future return to either one. -/
def Root (w : Word) := normal w ∧ Final true w ∧ Gate (seed w) stripe 1 ∧
  (step (seed w) 10=false ∨ step (seed w) 11=false)

theorem root (v : Word) : Root (load v) := by
  refine ⟨loaded _,ended _,⟨alternating,by decide,?_,Or.inl ?_⟩,Or.inl ?_⟩
  · intro i l
    exact (started _).1 i (by omega)
  · rw [firstTen]
    simp [packed,atBit,load]
  simp [seed,step,load,atBit,localRule]

theorem Paint.gate {x : Row} {i : Nat} {w : Word} (h : Paint x i w) (r : Root w) :
    Gate x stripe (2*↑i+1) := by
  refine ⟨alternating,low _,fun j l => h.1 j (by omega),?_⟩
  have e := bits h 0 10
  rw [Int.natCast_zero,Int.add_zero] at e
  rw [e,←firstTen w]
  exact r.2.2.1.2.2.2

variable {u w : Word}

private theorem origin (r : Root w) {a : Int} (h : Gate (seed w) stripe a) : a=1 := by
  have e := r.2.2.1.first
  rcases Int.lt_trichotomy a 1 with l|l|l
  · exact False.elim (h.first.2 (e.1 _ (by omega)))
  · exact l
  exact False.elim (e.2 (h.first.1 _ (by omega)))

private theorem closed (r : Root w) {a : Int} (h : Gate (step (seed w)) stripe a) :
    False := by
  have e := origin r h.prev
  rw [show a=5 by omega] at h
  have s := Center.word_bit (step (seed w)) 5 (show 5<10 by decide)
  have t := Center.word_bit (step (seed w)) 5 (show 6<10 by decide)
  rw [show (5:Int)+↑(5:Nat)=10 by decide] at s
  rw [show (5:Int)+↑(6:Nat)=11 by decide] at t
  rcases r.2.2.2 with p|p
  · rw [p] at s
    rcases h.2.2.2 with g|g <;> rw [g] at s <;> contradiction
  rw [p] at t
  rcases h.2.2.2 with g|g <;> rw [g] at t <;> contradiction

theorem Root.noGate (r : Root w) {a : Int} {n : Nat} (p : 0<n)
    (h : Gate (run (seed w) n) stripe a) : False := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.add_comm,run_add] at h
    exact closed r (rewind h)

theorem Root.noLoad (r : Root w) (s : Root u) {n : Nat} (p : 0<n)
    (e : evolve w n=u) : False := by
  have h := running w n
  rw [e] at h
  exact r.noGate p (h.gate s)

theorem Root.unique (r : Root w) (s : Root u) {m n : Nat}
    (e : evolve w m=evolve u n) : m=n ∧ w=u := by
  rcases Nat.lt_trichotomy m n with l|l|l
  · rw [show n=(n-m)+m by omega,add] at e
    exact False.elim (s.noLoad r (by omega : 0<n-m)
      (retained (s.1.always _) r.1 e.symm))
  · subst n
    exact ⟨rfl,retained r.1 s.1 e⟩
  rw [show m=(m-n)+n by omega,add] at e
  exact False.elim (r.noLoad s (by omega : 0<m-n)
    (retained (r.1.always _) s.1 e))

theorem unique {v w : Word} {m n : Nat}
    (e : evolve (load v) m=evolve (load w) n) : m=n ∧ v=w := by
  obtain ⟨h,k⟩ := (root v).unique (root w) e
  exact ⟨h,payload k⟩

end Rule30.WriteChain.Strip
