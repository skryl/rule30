import Rule30.PentaTollSwiftWakeBinaryRelay

/-!
The generated carry is a physical state bit. If A and B differ,
it is retained in the digit with delay two. If A and B agree,
the whole nine-ray region forgets the low carry after only two
updates. In either case the digit stores the right overflow on
every fourth tick from the first result onward.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Binary
open Clock Carrier
open Split.Full (carry)
set_option Elab.async false
set_option maxHeartbeats 1400000

def word (a b c : Bool) (t : Nat) := Split.iterate (packed a b c) t % 2^9

variable {a b c d e f g u v : Bool}

theorem cycleWest (a b d e c : Bool) : Returns (stage a b d e c) 8 5 4 := by
  have q : ∀ a b c : Bool,word a b c (5+4)=word a b c 5 := by decide +kernel
  have h : Nine (ray (stage a b d e c) (5+4)) (word a b c (5+4)) :=
    (load a b d e c).after _
  rw [q] at h
  exact h.agree ((load a b d e c).after 5)

theorem held (a b d e c : Bool) (m : Nat) :
    ray (stage a b d e c) (4+4*m) 8=carry a b c := by
  have k : ∀ a b c : Bool,(word a b c 4).testBit 8=carry a b c ∧
    (word a b c 8).testBit 8=carry a b c := by decide +kernel
  have h := load a b d e c
  cases m with
  | zero => exact ((h.after 4).2 8 (by decide)).symm.trans (k _ _ _).1
  | succ m =>
    rw [show 4+4*(m+1)=8+4*m by omega,
      ((cycleWest a b d e c).later (t:=8) (by decide)).times m 8 (by decide)]
    exact ((h.after 8).2 8 (by decide)).symm.trans (k _ _ _).2

theorem west (a b d e : Bool) (m : Nat) :
    run (seed a b d e) (5+4*m) (8-↑(5+4*m:Nat))=carry a b (d && e) := by
  have h := held a b d e (d && e) m
  rw [native,←Carrier.add,show 1+(4+4*m)=5+4*m by omega] at h
  exact h

theorem retained (q : a≠b) (d e c : Bool) :
    Returns (stage a b d e c) 8 0 4 := by
  have k : ∀ a b c : Bool,a≠b → word a b c (0+4)=word a b c 0 := by decide +kernel
  have h : Nine (ray (stage a b d e c) (0+4)) (word a b c (0+4)) :=
    (load a b d e c).after _
  rw [k _ _ _ q] at h
  exact h.agree ((load a b d e c).after 0)

theorem erased (a d e c f g u : Bool) (t : Nat) (h : 2≤t) :
    Agree 8 (ray (stage a a d e c) t) (ray (stage a a f g u) t) := by
  have k : ∀ a c u : Bool,word a a c 2=word a a u 2 := by decide +kernel
  have s : Nine (ray (stage a a d e c) 2) (word a a c 2) :=
    (load a a d e c).after _
  rw [k a c u] at s
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Carrier.add,Carrier.add]
  exact (s.agree ((load a a f g u).after 2)).after m

theorem stored (a b d e c : Bool) : Tap (stage a b d e c) 2 8 := by
  have facts : ∀ a b c : Bool,
      (∀ j : Fin 8,(word a b c 7).testBit j=(word a b c 5).testBit j) ∧
      (word a b c 9).testBit 8≠(word a b c 7).testBit 8 := by decide +kernel
  have r := load a b d e c
  have w : Returns (stage a b d e c) 7 5 2 := by
    intro j v
    by_cases z : j<0
    · rw [(r.1.after _).blank _ z,(r.1.after _).blank _ z]
    have k := (facts a b c).1 ⟨j.toNat,by omega⟩
    have eq := ((r.after 7).2 j.toNat (by omega)).symm.trans (k.trans
      ((r.after 5).2 j.toNat (by omega)))
    rw [Int.toNat_of_nonneg (by omega)] at eq
    exact eq
  obtain ⟨j,z⟩ := r.1.clocks (p:=2) (by decide)
  have u : j=8 := z.found (by decide) w (by
    exact fun e => (facts a b c).2 (((r.after 9).2 8 (by decide)).trans
      (e.trans ((r.after 7).2 8 (by decide)).symm)))
  rwa [u] at z

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Binary
