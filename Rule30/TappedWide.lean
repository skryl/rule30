import Rule30.TappedMuxRead

/-!
An extended window to locate and certify the next two taps, at
offsets −22 and −23. Sixty-four lanes cover two full returns of
the preceding processor.
-/
namespace Rule30.Ruler.Tapped.Six.Route.Wide
open Plan.Packed CoupledCPU

structure Band (x : Row) (a : Nat) : Prop where
  body : Packet.Has x (-40) 60 a
  tail : ∀ j ≥ 20, x j=background j

def strips (f : Nat → Nat) :=
  join 64 60 (blocks 64 (fun i => pack (fun j => (f j).testBit i) 64) 60) 0
def update64 (r : Nat) :=
  Batch.evolve 64 (join 64 60 r (Batch.fence 64)) 12 &&& ones (64*60)
def scan64 (r : Nat) : Nat → Nat
  | 0 => r
  | n+1 => match update64 r with
    | 0 => scan64 0 n
    | v+1 => scan64 (v+1) n

variable {i j r a : Nat} {x : Row}

private theorem inner (hj : j<64) (f : Nat → Nat) (n : Nat) (hi : i<n) :
    bit 64 (blocks 64 f n) i j = (f i).testBit j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [blocks]
    by_cases lt : i<n
    · rw [join_left hj lt,ih lt]
    rw [show i=n by omega,join_right (Nat.le_refl _)]
    simp [bit]

theorem strips_bit (hj : j<64) (f : Nat → Nat) (hi : i<60) :
    bit 64 (strips f) i j = (f j).testBit i := by
  rw [strips,join_left hj hi,inner hj _ _ hi,pack_bit]
  simp [hj]

def lane (r j : Nat) := pack (fun i => bit 64 r i j) 60
def accept (x : Row) (r j : Nat) := Band x (lane r j)

private theorem guard : Packet.Has background 20 40 CountRail.guard := by
  have tile (k : Int) : Packet.Has background (20*k) 20 (Weighted.code Weighted.pad) := by
    intro i hi
    rw [background,show ((20*k+↑i)%20).toNat = i by omega]
  exact (tile 1).append (tile 2)

theorem accept.step (hj : j<64) (h : accept x r j) :
    accept (frame x 12) (update64 r) j := by
  have t : Packet.Has x (-40+↑(60:Nat)) 40 CountRail.guard := by
    intro i hi
    rw [guard i hi,h.tail _ (by omega)];rfl
  have q := (h.body.append t).after (m:=60) 12 (by decide)
  have p : Batch.Fits 64 (join 64 60 r (Batch.fence 64)) j
      (join 1 60 (lane r j) CountRail.guard) (60+2*12) := by
    intro i hi
    have goal : (join 1 60 (lane r j) CountRail.guard).testBit i =
        bit 1 (join 1 60 (lane r j) CountRail.guard) i 0 := by simp [bit]
    rw [goal]
    by_cases lo : i<60
    · rw [join_left hj lo,join_left (by decide) lo]
      simp [bit,lane,pack_bit,lo]
    rw [join_right (by omega),join_right (by omega),Batch.fence,
        Batch.ribbon_bit hj _ (by omega)]
    simp [bit]
  constructor
  · intro i hi
    change (lane (update64 r) j).testBit i=frame x 12 (-40+i)
    have e := Batch.evolves (n:=60) (t:=12) p i hi
    have lt : 64*i+j<64*60 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 64 hi)
    unfold bit at e
    rw [lane,pack_bit]
    simp only [hi,decide_true,Bool.true_and]
    rw [bit,update64,Nat.testBit_and,e,q i hi,frame,ones_bit,
        show decide (64*i+j<64*60)=true by simp [lt],Bool.and_true]
    congr 1;omega
  intro k hk
  rw [same h.tail 12 k hk]
  exact congrFun (steady 1) k

theorem accept.many (hj : j<64) (h : accept x r j) (n : Nat) :
    accept (frame x (12*n)) (scan64 r n) j := by
  induction n generalizing x r with
  | zero => simpa [scan64,origin] using h
  | succ n ih =>
    have z := ih (accept.step hj h)
    rw [Nat.mul_succ,Nat.add_comm,add,scan64]
    split <;> rename_i e <;> rw [e] at z <;> exact z

theorem at_lane (hj : j<64) (f : Nat → Nat) :
    accept x (strips f) j ↔ Band x (f j) := by
  have eq (i : Nat) (hi : i<60) :
      (lane (strips f) j).testBit i=(f j).testBit i := by
    rw [lane,pack_bit,strips_bit hj f hi]
    simp [hi]
  constructor
  · intro h
    exact ⟨fun i hi => (eq i hi).symm.trans (h.body i hi),h.tail⟩
  intro h
  exact ⟨fun i hi => (eq i hi).trans (h.body i hi),h.tail⟩

def reference : Nat → Nat
  | 0 => 0xf8710fc710fc710
  | 1 => 0xf8710fc31e2b777
  | 2 => 0xf8710fc64872bba
  | 3 => 0xf8710fc24d29944
  | 4 => 0xf8710fc735b1c51
  | 5 => 0xf8710fc3288aa65
  | 6 => 0xf8710fc6748d667
  | 7 => 0xf8710fc26090842
  | 8 => 0xf8710fc717a7991
  | 9 => 0xf8710fc31aab6e1
  | 10 => 0xf8710fc64d4c39d
  | 11 => 0xf8710fc248ff0d3
  | 12 => 0xf8710fc731cf92e
  | 13 => 0xf8710fc32e7fccc
  | 14 => 0xf8710fc6726231e
  | 15 => 0xf8710fc26536ff4
  | 16 => 0xf8710fc7136c96f
  | 17 => 0xf8710fc31cb8444
  | 18 => 0xf8710fc64a3416e
  | 19 => 0xf8710fc24fd8504
  | 20 => 0xf8710fc7375951c
  | 21 => 0xf8710fc32a90e24
  | 22 => 0xf8710fc676b9109
  | 23 => 0xf8710fc26286966
  | 24 => 0xf8710fc714f0d8d
  | 25 => 0xf8710fc31864ec9
  | 26 => 0xf8710fc64f3a3f7
  | 27 => 0xf8710fc24a4eb59
  | 28 => 0xf8710fc73315fcd
  | 29 => 0xf8710fc32c9c384
  | 30 => 0xf8710fc670d265c
  | 31 => 0xf8710fc267b3d33
  | 32 => 0xf8710fc710b76d0
  | 33 => 0xf8710fc31e4be7a
  | 34 => 0xf8710fc64804a1e
  | 35 => 0xf8710fc24d5d4cc
  | 36 => 0xf8710fc735c0f2a
  | 37 => 0xf8710fc328f9322
  | 38 => 0xf8710fc674e1340
  | 39 => 0xf8710fc260d1ce0
  | 40 => 0xf8710fc717f536e
  | 41 => 0xf8710fc31ae3c8a
  | 42 => 0xf8710fc64d3fd7a
  | 43 => 0xf8710fc248bb7c7
  | 44 => 0xf8710fc73189eaf
  | 45 => 0xf8710fc32e24784
  | 46 => 0xf8710fc67226a1b
  | 47 => 0xf8710fc2654aebc
  | 48 => 0xf8710fc7131a2b9
  | 49 => 0xf8710fc31cc3eab
  | 50 => 0xf8710fc64a62f11
  | 51 => 0xf8710fc24fa029e
  | 52 => 0xf8710fc73703f08
  | 53 => 0xf8710fc32aec971
  | 54 => 0xf8710fc676e19af
  | 55 => 0xf8710fc262cdf53
  | 56 => 0xf8710fc714b7570
  | 57 => 0xf8710fc31821c49
  | 58 => 0xf8710fc64f73c0d
  | 59 => 0xf8710fc24a3d9cc
  | 60 => 0xf8710fc73340e66
  | 61 => 0xf8710fc32cd7657
  | 62 => 0xf8710fc67094e07
  | 63 => 0xf8710fc267df865
  | 64 => 0xf8710fc710ced91
  | _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem verified :
    scan64 (strips reference) 1024 = strips (fun j => reference (j+1)) := by
  decide +kernel

private theorem initial : ∀ i : Fin 60, (reference 0).testBit i.val =
    seed (-40+i.val) := by decide +kernel

theorem actual (k : Nat) (hk : k≤64) : Band (frame seed (12288*k)) (reference k) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,origin]
    exact ⟨fun i hi => initial ⟨i,hi⟩,fun j hj => patch.2 j (by omega)⟩
  | succ k ih =>
    have a : k<64 := by omega
    have b := (at_lane a reference).mpr (ih (by omega))
    have c := accept.many a b 1024
    rw [verified,at_lane a] at c
    rw [Nat.mul_succ,add]
    exact c

end Rule30.Ruler.Tapped.Six.Route.Wide
