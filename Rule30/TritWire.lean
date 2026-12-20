import Rule30.TritLatch
namespace Rule30.TritLatch
open Packet Plan.Packed

def phasePair (r : Nat) :=
  let q : Nat := 0xe659b0 >>> (2*(r%12))
  (q.testBit 0,q.testBit 1)

def Edge (x : Row) (j : Int) (r : Nat) :=
  x j=(phasePair r).1 ∧ (x j || x (j+1))=((phasePair r).1 || (phasePair r).2)

def Clear (x : Row) (j : Int) :=
  ∀ y : Row, (∀ i : Int, j≤i → y i=x i) → ¬pulse.fires y

private def pin (a r : Nat) :=
  ((a.testBit 0)==(phasePair r).1) &&
    ((a.testBit 0 || a.testBit 1)==((phasePair r).1 || (phasePair r).2))

private def valid (n a d : Nat) :=
  decide (2≤n ∧ d+1≤n) && pin a (216-d) &&
    (decide (d<2 ∨ d=3) || !agree (min d 7+1) (a >>> (d-7)) (0xd4 >>> (7-d)))

private def last (n a : Nat) : Nat → Bool
  | 0 => true
  | k+1 =>
    let d := 3*(k+1)
    let m := n-loss ((a >>> (n-6)) &&& 63)
    decide (7≤n) &&
      valid n a d && valid (n-2) (evolve a 1) (d-1) &&
      valid (n-4) (evolve a 2) (d-2) &&
      last m (evolve (a &&& ones n) 3) k

private def test (a : Nat) : Nat → Bool
  | 0 => true
  | k+1 =>
    pin a (216-(k+1)) && test (update 1 a) k

private def tandem (c d : Fin 3) := trit.prepend c (trit.command d)
private def motor (c s : Fin 3) := trit.prepend c (trit.state s)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem finalOK : ∀ c s : Fin 3, last 342 (motor c s) 72=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem earlierOK : ∀ c d : Fin 3, test (tandem c d) 216=true := by
  decide +kernel

variable {x y : Row} {j : Int} {a b n k r d : Nat}

private theorem pin_ok (h : Has x j n a) (v : pin a r=true) (hn : 2≤n) :
    Edge x j r := by
  simp only [pin,Bool.and_eq_true,beq_iff_eq,h 0 (by omega),h 1 (by omega),
    Int.natCast_zero,Int.add_zero,Int.natCast_one] at v
  exact v

def Last (x : Row) (d : Nat) :=
  Edge x (1-d) (216-d) ∧ (2≤d → d≠3 → Clear x (1-d))

private theorem valid_ok (h : Has x (1-(d:Int)) n a) (v : valid n a d=true) :
    Last x d := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
    Bool.not_eq_true] at v
  obtain ⟨⟨⟨hn,hd⟩,p⟩,q⟩ := v
  refine ⟨pin_ok h p hn,?_⟩
  intro large diff y same hit
  have away := q.resolve_left (by omega)
  suffices agree (min d 7+1) (a >>> (d-7)) (0xd4 >>> (7-d))=true by
    rw [this] at away
    contradiction
  rw [agree,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_and,ones_bit]
  by_cases hi : i<min d 7+1
  · rw [decide_eq_true hi,Bool.and_true,Bool.and_true,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight,h _ (by omega),
      pulse_bit hit _ (by omega),same _ (by omega)]
    congr 1
    omega
  simp [hi]

private theorem last_ok (h : Has x (1-↑(3*k:Nat)) n a) (v : last n a k=true)
    (ht : r<3*k) : Last (run x r) (3*k-r) := by
  induction k generalizing x n a r with
  | zero => omega
  | succ k ih =>
    rw [last] at v
    simp only [Bool.and_eq_true,decide_eq_true_eq] at v
    obtain ⟨⟨⟨⟨hn,v0⟩,v1⟩,v2⟩,next⟩ := v
    match r with
    | 0 => exact valid_ok h v0
    | 1 =>
      have u := h.after (m:=n-2) 1 (by omega)
      rw [show 1-↑(3*(k+1):Nat)+(↑(1:Nat):Int)=1-↑(3*(k+1)-1:Nat) by omega] at u
      exact valid_ok u v1
    | 2 =>
      have u := h.after (m:=n-4) 2 (by omega)
      rw [show 1-↑(3*(k+1):Nat)+(↑(2:Nat):Int)=1-↑(3*(k+1)-2:Nat) by omega] at u
      exact valid_ok u v2
    | r+3 =>
      have u := h.three (m:=n-loss ((a >>> (n-6)) &&& 63)) (by omega) (by
        have m : loss ((a >>> (n-6)) &&& 63)≤n := by
          unfold loss
          have l : (0xb6d9246dbb6d6db6db924924da4936924924924b6d936b76:Nat) >>>
              (3*((a >>> (n-6)) &&& 63)) &&& 7 ≤ 7 := Nat.and_le_right
          omega
        omega)
      rw [show 1-↑(3*(k+1):Nat)+(3:Int)=1-↑(3*k:Nat) by omega] at u
      rw [Nat.add_comm,run_add,show 3*(k+1)-(3+r)=3*k-r by omega]
      exact ih u next (by omega)

theorem last_packet {c s : Fin 3} (h : Has x (-215) 342 (trit.prepend c (trit.state s)))
    (ht : r<216) : Last (run x r) (216-r) :=
  last_ok h (finalOK c s) ht

private theorem test_ok (v : test a k=true) (ht : r<k) :
    pin (evolve a r) (216-(k-r))=true := by
  induction k generalizing r a with
  | zero => omega
  | succ k ih =>
    rw [test,Bool.and_eq_true] at v
    cases r with
    | zero => exact v.1
    | succ r => simpa only [evolve,Nat.succ_sub_succ_eq_sub] using ih (r:=r) v.2 (by omega)

theorem earlier {c s : Fin 3} (h : Has x j 652 (trit.prepend c (trit.command s)))
    (ht : r<216) : Edge (run x r) (j+r) r := by
  have u := test_ok (earlierOK c s) ht
  rw [show 216-(216-r)=r by omega] at u
  exact pin_ok (h.after (m:=2) r (by omega)) u (by omega)

/-- Verify a final packet from its row two ticks into the flight.
This lets a caller certify a local change after launch. -/
def remainderOK (n a : Nat) :=
  decide (2≤n) && valid n a 214 && last (n-2) (evolve a 1) 71

theorem remainder (h : Has x (-213) n a) (v : remainderOK n a=true)
    (ht : r<214) : Last (run x r) (214-r) := by
  simp only [remainderOK,Bool.and_eq_true,decide_eq_true_eq] at v
  cases r with
  | zero => exact valid_ok h v.1.2
  | succ r =>
    have g := h.after 1 (m:=n-2) (by omega)
    have e := last_ok (k:=71) g v.2 (r:=r) (by omega)
    rw [show r+1=1+r by omega,run_add,show 214-(1+r)=3*71-r by omega]
    exact e

end Rule30.TritLatch
