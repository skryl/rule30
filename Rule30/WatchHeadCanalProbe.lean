import Rule30.WatchHeadCanalKey

/-! A recurring test in the original phase-four medium. Sites
one through three are ready. The next five sites decide whether
to issue the first 01 in seven ticks or re-arm in thirteen.
The upper continuation is unrestricted after each rejection. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Probe
open Packet Plan.Packed

def Armed (x : Row) (b : Int) := Lower x b 4 ∧ Has x (b+1) 3 3
def request (x : Row) (b : Int) :=
  !(x (b+4)) || (!(x (b+5)) && !(x (b+6)) && (x (b+7) || x (b+8)))

def test (z : Nat) :=
  !z.testBit 3 || (!z.testBit 4 && !z.testBit 5 && (z.testBit 6 || z.testBit 7))

def path : Bool → Nat → List Nat
  | false, 0 => [11,27,43,59,91,107,123,155,171,187,219,235,251]
  | false, 1 => [8,24,40,72,104,136,152,168,200,232]
  | false, 2 => [28,44,108,124,156,172,220,236,252]
  | false, 3 => [7,39,71,103,135,167,231]
  | false, 4 => [8,56,104,120,136,184,200,232,248]
  | false, 5 => [13,29,45,77,125,141,157,173,205,221]
  | false, 6 => [4,20,36,68,100,116,132,148,164,212,228,244]
  | false, 7 => [14,22,54,62,86,110,126,142,150,182,190,206,238,246,254]
  | false, 8 => [3,19,35,51,67,83,115,131,147,163,179,195,211,243]
  | false, 9 => [4,28,60,92,100,116,132,156,180,188,196,220,228,244,252]
  | false, 10 => [6,14,22,38,62,70,110,134,142,150,166,190,198,206,230]
  | false, 11 => [10,18,34,50,58,66,106,114,122,130,138,146,162,178,186,194,202,210,234,242,250]
  | false, 12 => [10,26,30,42,62,74,94,102,118,122,138,154,158,170,182,190,198,202,218,222,230,246,254]
  | false, 13 => [3,11,19,27,35,43,59,67,75,107,123,131,139,147,155,163,171,187,195,219,227,235,251]
  | true, 0 => [3,19,35,51,67,75,83,99,115,131,139,147,163,179,195,203,211,227,243]
  | true, 1 => [4,28,52,60,92,100,116,120,132,156,180,188,196,216,220,228,244,248,252]
  | true, 2 => [6,12,14,22,38,62,70,76,86,110,134,140,142,150,166,190,198,206,214,230]
  | true, 3 => [10,18,23,34,50,58,66,82,106,114,119,122,130,138,146,151,162,178,186,194,202,210,215,234,242,247,250]
  | true, 4 => [10,16,26,30,42,48,62,74,80,94,102,118,122,138,144,154,158,170,176,182,190,198,202,218,222,230,240,246,254]
  | true, 5 => [2,10,18,25,26,34,42,57,58,66,74,89,106,122,130,138,146,153,154,162,170,185,186,194,217,218,226,234,249,250]
  | true, 6 => [6,10,14,26,42,46,54,62,74,78,102,106,118,122,134,138,142,154,170,174,182,190,198,202,206,218,230,234,238,246,250,254]
  | true, 7 => [3,11,19,27,35,43,59,67,75,83,99,107,115,123,131,139,147,155,163,171,187,195,203,211,219,227,235,243,251]
  | _,_ => []

def latency (r : Bool) := if r then 7 else 13

private def next (d z : Nat) (a : Bool) :=
  evolve (join 1 1 (clock (4+d)).toNat (join 1 8 z a.toNat)) 1%2^8

private theorem start : ∀ z : Fin 256, z.val%8=3 → z.val∈path (test z.val) 0 :=
  by decide +kernel

private theorem closed : ∀ r : Bool, ∀ d : Fin (latency r), ∀ z∈path r d.val,
    (clock (4+d.val)=false → z.testBit 0=false) ∧
    ∀ a : Bool, next d.val z a∈path r (d.val+1) := by decide +kernel

private theorem finish : ∀ r : Bool, ∀ z∈path r (latency r), z%8=3 := by decide +kernel

private theorem literal (x : Row) (j : Int) : Has x j 1 (x j).toNat := by
  intro i hi
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide

variable {x : Row} {b : Int}

private theorem load (h : Armed x b) :
    ∃ z∈path (request x b) 0, Has x (b+1) 8 z := by
  let z := Plan.Packed.pack (fun i => x (b+1+↑i)) 8
  have a : Has x (b+1) 8 z := by
    intro i hi
    rw [show z=Plan.Packed.pack (fun i => x (b+1+↑i)) 8 from rfl,Plan.Packed.pack_bit,
      decide_eq_true hi,Bool.true_and]
  have l : z<256 := by
    change z<2^8
    exact Plan.Packed.pack_lt ..
  have q : z%8=3 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases e : i<3
    · rw [show 8=2^3 by decide,Nat.testBit_mod_two_pow,decide_eq_true e,Bool.true_and,
        a i (by omega),←h.2 i e]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt z (by decide : 0<2^3))
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤i))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 3<2^3)
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))]
  have r : request x b=test z := by
    rw [test,a 3 (by decide),a 4 (by decide),a 5 (by decide),a 6 (by decide),a 7 (by decide)]
    simp [request,Int.add_assoc]
  rw [r]
  exact ⟨z,start ⟨z,l⟩ q,a⟩

def Track (x : Row) (b : Int) (r : Bool) (d : Nat) :=
  Lower x b (4+d) ∧ ∃ z∈path r d, Has x (b+1) 8 z

private theorem forward {r : Bool} {d : Nat} (h : Track x b r d) (l : d<latency r) :
    ¬hit x b ∧ Track (Rule30.step x) b r (d+1) := by
  obtain ⟨q,z,hz,u⟩ := h
  have e : (clock (4+d)=false → z.testBit 0=false) ∧
      ∀ a : Bool, next d z a∈path r (d+1) := closed r ⟨d,l⟩ _ hz
  have g : ¬hit x b := by
    rintro ⟨a,c⟩
    rw [q.current] at a
    have v := u 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero,e.1 a,c] at v
    contradiction
  refine ⟨g,by rw [←Nat.add_assoc];exact q.next g,_,e.2 (x (b+1+↑(8:Nat))),?_⟩
  have m := literal x b
  rw [q.current] at m
  have v := (m.append (u.append (literal x _))).after (m:=8) 1 (by decide)
  intro i hi
  rw [next,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact v _ hi

theorem runTest (h : Armed x b) :
    trace x b 4 (latency (request x b)) ∧
    Has (run x (latency (request x b))) (b+1) 3 3 := by
  let r := request x b
  have a (i : Nat) (l : i≤latency r) : Track (run x i) b r i := by
    induction i with
    | zero => exact ⟨h.1,load h⟩
    | succ i ih => exact (forward (ih (by omega)) l).2
  obtain ⟨q,z,hz,u⟩ := a _ (Nat.le_refl _)
  refine ⟨⟨fun i hi => ⟨(a i (Nat.le_of_lt hi)).1,(forward (a i (Nat.le_of_lt hi)) hi).1⟩,q⟩,?_⟩
  intro i hi
  have e : z%2^3=3 := finish r _ hz
  rw [←e,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact u i (by omega)

theorem high (h : Armed x b) (a : request x b=true) : First x b 7 := by
  have r := runTest h
  rw [a,show latency true=7 from rfl] at r
  exact ⟨⟨r.1.2.current,by simpa using (r.2 0 (by decide)).symm⟩,fun i l => (r.1.1 i l).2⟩

theorem low (h : Armed x b) (a : request x b=false) :
    trace x b 4 13 ∧ Armed (run x 13) b := by
  have r := runTest h
  rw [a,show latency false=13 from rfl] at r
  exact ⟨r.1,r.1.2.phase (by decide),r.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Probe
