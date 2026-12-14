import Rule30.RulerCarry

/-!
Two disjoint ten-cell edits, each harmless forever by itself, together
launch an infinite sequence of writes. The decision is visible both at a
stationary detector and along an unbounded trajectory moving to the left.
-/
namespace Rule30.Collision
open Packet Plan.Packed Ruler

def patch (a b : Bool) : Nat :=
  0x3f1c40710fc710 ^^^ (if a then 0x380cbc000 else 0) ^^^
    (if b then 0x380cbc00000000 else 0)

def row (a b : Bool) : Row := fun j =>
  if j < 0 then background j
  else if j < 54 then (patch a b).testBit j.toNat else background (j-54)

theorem tails (a b : Bool) (j : Int) :
    (j < 0 → row a b j = background j) ∧
    (54 ≤ j → row a b j = background (j-54)) := by
  constructor
  · intro h; simp [row,h]
  intro h;simp [row,show ¬j<0 by omega,show ¬j<54 by omega]

theorem independent (a b : Bool) (i : Int) :
    (i < 34 → row a b i = row a false i) ∧
    (34 ≤ i → row a b i = row false b i) := by
  by_cases lo : i<0
  · simp [row,lo]
  by_cases hi : i<54
  · have e : ∀ x y : Bool, ∀ t : Fin 54,
        (t.val < 34 → (patch x y).testBit t.val = (patch x false).testBit t.val) ∧
        (34 ≤ t.val → (patch x y).testBit t.val = (patch false y).testBit t.val) := by decide +kernel
    simp only [row,lo,hi,if_false,if_true]
    exact ⟨fun h => (e a b ⟨i.toNat,by omega⟩).1 (by dsimp;omega),
      fun h => (e a b ⟨i.toNat,by omega⟩).2 (by dsimp;omega)⟩
  simp [row,lo,hi]

private def sample : Bool → Bool → Nat
  | false,false => 0x3f1c43f1c43f1c40710fc710fc710fc710fc710
  | false,true  => 0x3f1c43f1c40710fc710fc710fc710fc710fc710
  | true,false  => 0x3f1c43f1c43f1c43f1c40710fc710fc710fc710
  | true,true   => 0x3f1c43f1c40710fff1c40710fc710fc710fc710

private theorem sampled (a b : Bool) : Has (row a b) (-60) 154 (sample a b) := by
  have h : ∀ a b : Bool, ∀ i : Fin 154,
      (sample a b).testBit i.val = row a b (-60+i.val) := by decide +kernel
  exact fun i hi => h a b ⟨i,hi⟩

private theorem near (a b : Bool) (t : Nat) (ht : t ≤ 12)
    (j : Int) (hj : -60 ≤ j) (endp : j < 70) :
    (evolve (sample a b) t).testBit (j+60).toNat = frame (row a b) t j := by
  have e := ((sampled a b).after (m:=130) t (by omega)) (j+60).toNat (by omega)
  rw [show (-60:Int)+↑t+↑(j+60).toNat=j+↑t by omega] at e
  exact e

private theorem far (a b : Bool) (j : Int) (h : 54 ≤ j) :
    frame (row a b) 12 j = row a b j := by
  have eq (t : Nat) (i : Int) (hi : 54 ≤ i) :
      frame (row a b) t i = frame background t (i-54) := by
    induction t generalizing i with
    | zero => rw [origin,origin];exact (tails a b i).2 hi
    | succ t ih =>
      have tick (x : Row) (n : Nat) (j : Int) : frame x (n+1) j =
          localRule (frame x n j) (frame x n (j+1)) (frame x n (j+2)) := by
        simp only [frame,run,step]
        congr 1 <;> congr 1 <;> omega
      rw [tick,tick,ih _ hi,ih _ (by omega),ih _ (by omega),
        show i+1-54=i-54+1 by omega,show i+2-54=i-54+2 by omega]
  rw [eq _ _ h,show 12=12*1 by rfl,steady,(tails a b j).2 h]

theorem before (a b : Bool) (j : Int) (h : j < 0) :
    frame (row a b) 12 j = row a b j := by
  by_cases close : -60 ≤ j
  · have check : ∀ a b : Bool, ∀ i : Fin 60,
        (evolve (sample a b) 12).testBit i.val = row a b (-60+i.val) := by decide +kernel
    rw [← near a b 12 (by decide) j close (by omega),check a b ⟨(j+60).toNat,by omega⟩]
    congr 1;dsimp only;omega
  have eq : frame (row a b) 12 j = frame background 12 j :=
    light_cone (fun k lo hi => (tails a b k).1 (by omega))
  rw [eq,show 12=12*1 by rfl,steady,(tails a b j).1 h]

/-- In each of the three inactive cases the complete row is restored
after translating by twelve sites every twelve ticks. -/
theorem quiet (a b : Bool) (off : (a && b)=false) : frame (row a b) 12 = row a b := by
  funext j
  by_cases lo : j < 0
  · exact before _ _ _ lo
  by_cases hi : 54 ≤ j
  · exact far _ _ _ hi
  have check : ∀ a b : Bool, (a && b)=false → ∀ i : Fin 54,
      (evolve (sample a b) 12).testBit (i.val+60) = row a b i.val := by decide +kernel
  rw [← near a b 12 (by decide) j (by omega) (by omega),
    show (j+60).toNat = j.toNat+60 by omega]
  exact (check a b off ⟨j.toNat,by omega⟩).trans (by congr 1;dsimp only;omega)

/-- The newly written low bit of the pulse flag on the active branch.
The two input values are represented by disjoint changes to the seed. -/
theorem writes (a b : Bool) :
    run (row a b) 12 27 = (row a b 15 ^^ (a && b)) := by
  change frame (row a b) 12 15 = _
  rw [← near a b 12 (by decide) 15 (by decide) (by decide)]
  decide +revert +kernel

private theorem launch :
    Weighted.Ready (run (row true true) 12) 12 (pulse true) [] := by
  constructor
  · intro k i hi
    let j : Int := -20*(k+1:Int)+↑i
    have e := before true true j (by unfold j;omega)
    rw [(tails _ _ _).1 (by unfold j;omega)] at e
    rw [frame,background,show (j%20).toNat = i by unfold j; omega,
      show j+↑(12:Nat) = 12-20*(↑k+1)+↑i by unfold j;omega] at e
    exact e.symm
  intro i hi
  have h : ∀ i : Fin 16, (trit.state (pulse true)).testBit i.val =
      (evolve (sample true true) 12).testBit (i.val+60) := by decide +kernel
  rw [h ⟨i,hi⟩,show i+60 = ((i:Int)+60).toNat by omega,near _ _ _ (by decide) _ (by omega) (by omega)]
  unfold frame
  congr 1;omega

/- The active right half returns after 65,536 twelve-tick beats.
The certificate runs 128 segments of 512 beats in parallel. -/
private def initial : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000000000000000000000000003333333333333333333333333333333369696969696969696969696969696969555555555555555555555555555555555da25da25da25da25da25da25da25da2880688068806880688068806880688063953c6ac3953c6ac3953c6ac3953c6ac5c2e96115c2e96115c2e96115c2e9611e1e35a5ce1e35a5ce1e35a5ce1e35a5c93108d376cef72c893108d376cef72c8cef5b0dc1796f3ef310a4f23e8690c105def11a347ec814503d6fcf819d56c1e
private def finalState : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000555555555555555555555555555555550000000000000000000000000000000099999999999999999999999999999999b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa2ed12ed12ed12ed12ed12ed12ed12ed1440344034403440344034403440344031ca9e3561ca9e3561ca9e3561ca9e356ae174b08ae174b08ae174b08ae174b0870f1ad2e70f1ad2e70f1ad2e70f1ad2e4988469bb677b9644988469bb677b964677ad86e0bcb79f798852791f43486082ef788d1a3f640a281eb7e7c0ceab60f
private def guard : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def packedSteps (r : Nat) : Nat → Nat
  | 0 => r
  | t+1 => update 128 (packedSteps r t)

private def beat (r : Nat) := (packedSteps r 12 &&& ones (128*54)) ||| guard

private def execute (r : Nat) : Nat → Nat
  | 0 => r
  | n+1 => execute (beat r) n

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 30000 in
private theorem checked : execute initial 512 = finalState := by decide +kernel

private def line := row true true

private theorem right_all (n : Nat) (j : Int) (hj : 54 ≤ j) :
    frame line (12*n) j = line j := by
  induction n with
  | zero => rw [Nat.mul_zero,origin]
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,add]
    exact (same (x:=frame line 12) (y:=line) (a:=54) (far true true) _ _ hj).trans ih

private def Tracks (r k n : Nat) := ∀ i : Nat, i < 78 → bit 128 r i k = frame line (12*n) i

private theorem start : Tracks initial 0 0 := by
  intro i hi
  rw [Nat.mul_zero,origin]
  exact (show ∀ i : Fin 78, bit 128 initial i.val 0 = line i.val by decide +kernel) ⟨i,hi⟩

private theorem guard_ok (i k : Nat) (hi : i < 78) (hk : k < 128) :
    bit 128 guard i k = if i < 54 then false else line i := by
  have eq : ∀ i : Fin 78, ∀ k : Fin 128,
      bit 128 guard i.val k.val = if i.val < 54 then false else line i.val := by decide +kernel
  exact eq ⟨_,hi⟩ ⟨_,hk⟩

private theorem rotated (i k : Nat) (hi : i < 78) (hk : k < 128) :
    bit 128 initial i ((k+1)%128) = bit 128 finalState i k := by
  have eq : ∀ i : Fin 78, ∀ k : Fin 128,
      bit 128 initial i.val ((k.val+1)%128) = bit 128 finalState i.val k.val := by decide +kernel
  exact eq ⟨_,hi⟩ ⟨_,hk⟩

private theorem track_steps {r k n : Nat} (h : Tracks r k n) (t i : Nat) (lt : i+2*t<78) :
    bit 128 (packedSteps r t) i k = frame line (12*n+t) i := by
  induction t generalizing i with
  | zero => exact h i (by omega)
  | succ t ih =>
    rw [packedSteps,update_bit,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    simp only [frame,← Nat.add_assoc,run,step]
    congr 1 <;> congr 1 <;> omega

private theorem next {r k n : Nat} (hk : k<128) (h : Tracks r k n) :
    Tracks (beat r) k (n+1) := by
  intro i hi
  have bit_eq : bit 128 (beat r) i k =
      ((bit 128 (packedSteps r 12) i k && decide (128*i+k<128*54)) || bit 128 guard i k) := by
    simp only [beat,Plan.Packed.bit,Nat.testBit_or,Nat.testBit_and,ones_bit]
  rw [bit_eq,guard_ok _ _ hi hk]
  by_cases low : i < 54
  · simp [low,show 128*i+k<128*54 by omega,Nat.mul_succ,track_steps h 12 i (by omega)]
  simp [low,show ¬128*i+k<128*54 by omega,right_all (n+1) i (by omega)]

private theorem segment {r k n : Nat} (hk : k<128) (h : Tracks r k n) (d : Nat) :
    Tracks (execute r d) k (n+d) := by
  induction d generalizing r n with
  | zero => exact h
  | succ d ih =>
    rw [execute,show n+(d+1)=n+1+d by omega]
    exact ih (next hk h)

private theorem lap (k : Nat) : Tracks initial (k%128) (512*k) := by
  induction k with
  | zero => exact start
  | succ k ih =>
    have e := segment (by omega) ih 512
    rw [checked,← Nat.mul_succ] at e
    intro i hi
    rw [show (k+1)%128=(k%128+1)%128 by omega,rotated _ _ hi (by omega)]
    exact e i hi

private theorem reset (j : Int) (hj : 0 ≤ j) :
    frame (row true true) (12*65536) j = row true true j := by
  by_cases h : 54 ≤ j
  · exact right_all 65536 j h
  have e := (lap 128 j.toNat (by omega)).symm.trans (start j.toNat (by omega))
  rw [Nat.mul_zero,origin,Int.toNat_of_nonneg hj] at e
  exact e

def engine : Engine where
  x := row true true
  period := 65536
  delay := 1
  flag := true
  fast := by decide
  reset := reset
  left := by
    intro k i hi
    rw [(tails _ _ _).1 (by omega),background]
    congr 1;dsimp only;omega
  launch := launch

/-- The output pulse advances without intervention by eight sites to the
left every twelve ticks. -/
theorem advancing (n : Nat) :
    Has (run (row true true) (12+12*n)) (12-8*(n:Int)) 16 0x8710 := by
  have h := (engine.launched n).reg
  rw [show ↑(12*engine.delay+12*n)-(20:Int)*↑n=12-8*↑n by
    change ↑(12*1+12*n:Nat)-(20:Int)*↑n=_;omega] at h
  exact h

/-- The same sixteen physical sites are tested at all ticks. -/
def alarm (x : Row) (j : Int) := Has x j 16 0x8710

set_option maxHeartbeats 3000000 in
private theorem no_hit : ∀ a b : Bool, (a && b)=false → ∀ t : Fin 12, ∀ i : Fin 114,
    agree 16 (evolve (sample a b) t.val >>> i.val) 0x8710 = false := by decide +kernel

private theorem range_safe (a b : Bool) (off : (a && b)=false) (t : Nat) (lt : t < 12)
    (j : Int) (lo : -60 ≤ j) (hi : j < 54) : ¬ alarm (frame (row a b) t) j := by
  intro h
  let i := (j+60).toNat
  have impossible := no_hit a b off ⟨t,lt⟩ ⟨i,by unfold i;omega⟩
  have e : agree 16 (evolve (sample a b) t >>> i) 0x8710 = true := by
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,ones_bit]
    by_cases small : k < 16
    · rw [h k small,← near a b t (by omega) _ (by omega) (by omega),
        show i+k=(j+↑k+60).toNat by unfold i;omega]
    simp [small]
  exact Bool.false_ne_true (impossible.symm.trans e)

private theorem safe (a b : Bool) (off : (a && b)=false) (t : Nat) (ht : t < 12)
    (j : Int) : ¬ alarm (frame (row a b) t) j := by
  by_cases mid : -60 ≤ j ∧ j < 54
  · exact range_safe _ _ off t ht j mid.1 mid.2
  let r := if j < 0 then j else j-54
  let k := -60 + r%20
  have ko : -60 ≤ k ∧ k ≤ -41 := by unfold k;omega
  have orig (u : Int) (hu : 0 ≤ u) (v : u ≤ 37) : row a b (k+u) = row a b (j+u) := by
    rw [(tails _ _ _).1 (by omega)]
    by_cases left : j < 0
    · rw [(tails _ _ _).1 (by omega),background,background]
      simp only [k,r,left,if_true]
      congr 1;omega
    rw [(tails _ _ _).2 (by omega),background,background]
    simp only [k,r,left,if_false]
    congr 1;omega
  intro hit
  apply range_safe _ _ off t ht k ko.1 (by omega)
  intro i hi
  rw [hit i hi]
  have eq (n : Nat) (u : Int) (lo : 0 ≤ u) (max : u+2*n ≤ 37) :
      frame (row a b) n (j+u) = frame (row a b) n (k+u) := by
    induction n generalizing u with
    | zero => rw [origin];exact (orig u lo (by omega)).symm
    | succ n ih =>
      have tick (x : Row) (n : Nat) (j : Int) : frame x (n+1) j =
          localRule (frame x n j) (frame x n (j+1)) (frame x n (j+2)) := by
        simp only [frame,run,step]
        congr 1 <;> congr 1 <;> omega
      rw [tick,tick,Int.add_assoc j u 1,Int.add_assoc j u 2,Int.add_assoc k u 1,Int.add_assoc k u 2,
        ih _ lo (by omega),ih _ (by omega) (by omega),ih _ (by omega) (by omega)]
  exact eq t i (by omega) (by omega)

/-- No occurrence anywhere in spacetime on any inactive input. -/
theorem silent (a b : Bool) (off : (a && b)=false) (t : Nat) (j : Int) :
    ¬ alarm (run (row a b) t) j := by
  have reduce (s : Nat) : frame (row a b) s = frame (row a b) (s%12) := by
    induction s using Nat.strongRecOn with
    | ind s ih =>
      by_cases lt : s < 12
      · rw [Nat.mod_eq_of_lt lt]
      rw [show s=12+(s-12) by omega,add,quiet _ _ off,ih _ (by omega),
        show (12+(s-12))%12=(s-12)%12 by omega]
  intro h
  apply safe a b off (t%12) (by omega) (j-t)
  rw [← reduce]
  intro i hi
  rw [h i hi,frame,show j-↑t+↑i+↑t=j+↑i by omega]

/-- Every one of these fixed windows gives a correct, always enabled
detector. No clock is needed to interpret an occurrence. -/
theorem detects (a b : Bool) (n : Nat) :
    (∃ t, alarm (run (row a b) t) (12-8*(n:Int))) ↔ (a && b)=true := by
  constructor
  · rintro ⟨t,h⟩
    cases e : a && b
    · exact False.elim (silent a b e t _ h)
    rfl
  intro e
  rw [Bool.and_eq_true] at e
  obtain ⟨rfl,rfl⟩ := e
  exact ⟨12+12*n,advancing n⟩

/-- Departure from the original tape reaches arbitrarily distant moving
register positions, tested at the common twelve-tick phases. -/
def reaches (x : Row) := ∀ N : Nat, ∃ j : Int, j < -↑N ∧
    ∃ m : Nat, 0 < m ∧ frame x (12*m) j ≠ x j

theorem branch (a b : Bool) : reaches (row a b) ↔ (a && b)=true := by
  constructor
  · intro h
    cases ab : a && b
    · obtain ⟨j,_,m,_,diff⟩ := h 0
      have still (m : Nat) : frame (row a b) (12*m) = row a b := by
        induction m with
        | zero => exact origin _
        | succ m ih => rw [Nat.mul_succ,add,ih,quiet _ _ ab]
      exact False.elim (diff (congrFun (still m) j))
    rfl
  intro ab
  rw [Bool.and_eq_true] at ab
  obtain ⟨rfl,rfl⟩ := ab
  intro N
  refine ⟨site (engine.tap N),?_,engine.period*2^N,?_,(engine.edge N).1⟩
  · have := engine.distance N
    unfold site;omega
  exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide : 0<2))

/-- At every depth the currently stored phase bit changes a second
site. This action repeats on the same unedited active orbit. -/
theorem carry (i m : Nat) :
    let y := frame (row true true) (engine.spacing i*m)
    let b := y (engine.fromSite i) ^^ row true true (engine.fromSite i)
    b = decide (m%2=1) ∧
      frame (row true true) (engine.spacing i*(m+1)) (engine.toSite i) =
        (y (engine.toSite i) ^^ (engine.bias i 0 ^^ b)) := by
  have h := engine.carry i 0 m
  simp only [Nat.add_zero,origin] at h
  exact h

end Rule30.Collision
