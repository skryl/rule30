import Rule30.CanalBallotReleaseSlot

/-! The independent occupancy change replaces exactly the
generated suffix in the cyclic tag computation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Release.Slot
open Pending (Seed projected window)
set_option Elab.async false
set_option maxRecDepth 7300
set_option maxHeartbeats 11000000

variable {x : Row} {b s i : Int} {p q c : Bool} {k t : Nat}

theorem step (x : Row) (b : Int) (t : Nat) (l : i≤b-41) :
    path x b (t+1) i=Rule30.step (path x b t) i := by
  by_cases f : t<55
  · rw [path,Repair.intervene,if_pos (by omega),Repair.intervene,if_pos (by omega),run]
  by_cases g : t=55
  · subst t
    change Gate.switch (run x 56) (b-11) true i=run x 56 i
    rw [Gate.switch,decide_eq_false (by omega),Bool.false_and,Bool.xor_false]
  rw [later _ _ (by omega),run,run]

theorem clock (x : Row) (b : Int) (z : Lower x s k) (l : s≤b-41)
    (a : ∀j<t,¬hit (path x b j) s) :
    Lower (path x b t) s (k+t) := by
  induction t with
  | zero => exact z
  | succ t ih =>
    have w := (ih (fun j u => a j (by omega))).next (a t (by omega))
    intro j
    rw [step _ _ _ (by omega),←Nat.add_assoc]
    exact w j

private theorem table (p q c : Bool) : Pending.bit p q=true → ∀i : Fin 7,
    let j := 19+i.val
    let n := tick j-56
    let z := Gate.advance n 68 (altered p q c)
    (j≤20 ∨ c=false) →
    Gate.toward n 68 (altered p q c) z=true ∧
    generatedTape (fun a => z.testBit a.val) j=(current p q (!c) j).tape := by
  cases p <;> cases q <;> cases c <;> decide +kernel

private theorem signal : ∀p q c : Bool,Pending.bit p q=true →
    (altered p q c).testBit 17=true ∧ (altered p q c).testBit 29=(!c) ∧
      (Gate.advance 8 68 (altered p q c)).testBit 26=(!c) := by decide +kernel

theorem cause (h : Seed x b p q c) (g : Pending.bit p q=true) :
    path x b 56 (b-23)=true ∧ path x b 56 (b-11)=(!c) ∧
      path x b 64 (b-14)=(!c) := by
  have a := initial h
  have z := (a.play (table p q c g 1 (.inl (by decide))).1 (by decide)).2
  change Gate.Match (run (start x b) 8) (b-41) (515-8) (68+8)
    (Gate.advance 8 68 (altered p q c)) at z
  rw [show 64=56+8 by decide,after56,show 56=56+0 by decide,after56,run,
      show b-23=b-41+1+↑(17:Nat) by omega,show b-11=b-41+1+↑(29:Nat) by omega,
      show b-14=b-41+1+↑(26:Nat) by omega,a.read (by decide),a.read (by decide),
      z.read (by decide)]
  exact signal p q c g

theorem finite (h : Seed x b p q c) (g : Pending.bit p q=true)
    (d : k≤20 ∨ c=false) (l : k<26) :
    read (path x b) b k=(current p q (if k<19 then c else !c) k).tape := by
  rw [read,if_pos l]
  by_cases j : k<19
  · have y := boot h false false (k:=k) (by omega)
    rw [Pending.genuine,ordinary] at y
    have t : tick k<56 := (show ∀a : Fin 19,tick a.val<56 by decide) ⟨k,j⟩
    rw [sample,path,Repair.intervene,if_pos t,if_pos j]
    exact y
  rw [if_neg j]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt j)
  have r : i<7 := by omega
  have t : 56≤tick (19+i) ∧ tick (19+i)≤266 :=
    (show ∀k : Fin 7,56≤tick (19+k.val) ∧ tick (19+k.val)≤266 by decide) ⟨i,r⟩
  obtain ⟨f,w⟩ := table p q c g ⟨i,r⟩ d
  have z := ((initial h).play f (by dsimp;omega)).2
  rw [sample,path,Repair.intervene,if_neg (by omega)]
  change generatedTape (window (run (start x b) (tick (19+i)-56)) b) (19+i)=_
  rw [projected z (by dsimp;omega)]
  exact w

theorem display (h : Seed x b p q c) (g : Pending.bit p q=true)
    (k : Nat) (d : k≤20 ∨ c=false) :
    read (path x b) b k=(current p q (if k<19 then c else !c) k).tape := by
  by_cases l : k<26
  · exact finite h g d l
  have z := d.resolve_left (by omega)
  subst c
  have q0 : Pending.active p q true false false=false := by
    unfold Pending.active Pending.wait Pending.head
    rw [g]
    rfl
  have j := Pending.direct b p q true
  have w := suffix j (by decide) q0 (k:=k) (by omega)
  have y : Lower (path x b (date k)) (b-41) (12+date k) := by
    refine clock x b (Junction.seenOf h.begin).1 (by omega) ?_
    intro i _
    simpa only [Int.natCast_zero,Int.mul_zero,Int.sub_zero] using deny h g 0 i
  rw [ordinary,read,if_neg l,readCell (fixed j (by decide) q0 _)] at w
  rw [read,if_neg l,readCell y,if_neg (by omega)]
  exact w

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Release.Slot
