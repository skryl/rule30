import Rule30.BobbinLogicTailPrimeEpochSwitchMarkerPair

/-! A literal pair followed by three correction bits can receive the
travelling control at every positive multiple of four ticks. -/

namespace Rule30.WriteChain.Marker

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

/-- From low bits to high, x, y, x XOR y, x, y. -/
def packet : Bool → Bool → Nat
  | false, false => 0
  | false, true => 22
  | true, false => 13
  | true, true => 27

theorem packetBits : ∀ x y : Bool,
    let w := (packet x y).testBit
    w 0=x ∧ w 1=y ∧ w 2=(x ^^ y) ∧ w 3=x ∧ w 4=y := by
  decide +kernel

/-- With a delay of d, place the destination on ray 2d. The suffix
starting at offset four of the next control word is left arbitrary. -/
def station (d : Nat) (c x y : Bool) (tail : Tape) : Tape := fun j =>
  if j < 2*d-1 then corridor c j else
  if j < 2*d+4 then (packet x y).testBit (j-(2*d-1)) else tail (j-2*d)

theorem literals (d : Nat) (hd : 4≤d) (c x y : Bool) (tail : Tape) :
    let w := station d c x y tail
    Marked w c ∧ w (2*d-1)=x ∧ w (2*d)=y := by
  have h := packetBits x y
  dsimp only
  constructor
  · unfold Marked
    simp only [station,if_pos (show 0 < 2*d-1 by omega),if_pos (show 1 < 2*d-1 by omega),
      if_pos (show 2 < 2*d-1 by omega),if_pos (show 3 < 2*d-1 by omega)]
    exact ⟨rfl,rfl,rfl,rfl⟩
  constructor
  · rw [station,if_neg (by omega),if_pos (by omega),Nat.sub_self]
    exact h.1
  rw [station,if_neg (by omega),if_pos (by omega),show 2*d-(2*d-1)=1 by omega]
  exact h.2.1

theorem clear (c : Bool) (j : Nat) (h : 4≤j) : corridor c j=false := by
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le h
  rw [e,Nat.add_comm]
  rfl

theorem offset (w : Tape) (i t j : Nat) :
    evolve (fun k => w (i+k)) t j = evolve w t (i+j) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [evolve,evolve,shift,shift,ih,ih,ih,←Nat.add_assoc,←Nat.add_assoc]

theorem coast (c : Bool) : evolve (corridor c) 4 = corridor c := by
  rw [evolve,evolve,evolve,evolve,evolve,advances,advances,advances,advances]
  simp only [Bool.not_not]

private theorem fixed : ∀ x y : Bool, ∀ i : Fin 5,
    (grow (packet x y <<< 8) 4).testBit i = (packet x y).testBit i := by
  decide +kernel

/-- Four ticks nearer the next packet, the first five bits of that
packet have returned. Later cells need a separate return argument. -/
theorem approach (d : Nat) (hd : 4≤d) (c x y : Bool) (tail : Tape) (j : Nat)
    (hj : j < 2*d+4) :
    evolve (station (d+4) c x y tail) 4 j = station d c x y tail j := by
  by_cases h : j < 2*d-1
  · have e : ∀k, k < 2*(d+4)-1 → station (d+4) c x y tail k=corridor c k :=
      fun k l => if_pos l
    rw [cone e 4 j (by omega),coast,station,if_pos h]
  let s := 2*d-1
  have h0 : 4 ≤ s := by unfold s;omega
  have hs : s+8 = 2*(d+4)-1 := by unfold s;omega
  have e : ∀ k, k < 13 → station (d+4) c x y tail (s+k) =
      (packet x y <<< 8).testBit k := by
    intro k hk
    rw [station,Nat.testBit_shiftLeft]
    by_cases l : k < 8
    · rw [if_pos (by omega),clear _ _ (by omega)]
      simp [show ¬8 ≤ k by omega]
    rw [if_neg (by omega),if_pos (by omega),show s+k-(2*(d+4)-1)=k-8 by omega]
    simp [show 8 ≤ k by omega]
  have hj' : j-s < 5 := by unfold s;omega
  have r := cone (a := fun k => station (d+4) c x y tail (s+k)) e 4 (j-s) (by omega)
  rw [offset,show s+(j-s)=j by unfold s;omega,packed,fixed x y ⟨j-s,hj'⟩] at r
  conv => rhs; rw [station,if_neg h,if_pos hj]
  exact r

private theorem start : ∀ c x y : Bool, ∀ i : Fin 12,
    station 4 c x y (fun _ => false) i =
      (12 + c.toNat + (packet x y <<< 7)).testBit i := by
  decide +kernel

private theorem finish : ∀ c x y : Bool,
    Marked (grow (12+c.toNat+(packet x y <<< 7)) 4).testBit (gate c x y) := by
  decide +kernel

theorem markedOf {w v : Tape} {c : Bool} (h : Marked w c)
    (eq : ∀ j, j<4 → v j=w j) : Marked v c := by
  unfold Marked
  rw [eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)]
  exact h

theorem collision (k : Nat) (c x y : Bool) (tail : Tape) :
    let d := 4*(k+1)
    Marked (evolve (station d c x y tail) d) (gate c x y) := by
  induction k with
  | zero =>
    have eq : ∀j, j<12 → station 4 c x y tail j =
        (12+c.toNat+(packet x y <<< 7)).testBit j := by
      intro j hj
      rw [←start c x y ⟨j,hj⟩]
      simp only [station,show 2*4+4=12 by decide,if_pos hj]
    apply markedOf (finish c x y)
    intro j hj
    rw [←packed]
    exact cone eq 4 j (by omega)
  | succ k ih =>
    let d := 4*(k+1)
    change Marked (evolve (station (d+4) c x y tail) (d+4)) _
    have h : 4≤d := by unfold d;omega
    rw [Nat.add_comm d 4,plus,Nat.add_comm 4 d]
    exact markedOf ih (fun j hj => cone (approach d h c x y tail) d j (by omega))

end Rule30.WriteChain.Marker
