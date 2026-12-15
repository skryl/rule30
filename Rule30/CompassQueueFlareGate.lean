import Rule30.CompassQueueFlareWave

/-! The first time four fixed cells differ from 0001 at an
eleven-tick strobe launches the wave. No capture time or upper
continuation is prescribed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short crop)

def Armed (x : Row) (a : Int) := Base x a 47 ∧ word x a 4=8

def release (x : Row) (a : Int) (k : Nat) :=
  word (run x (11*k)) a 4≠8

def onset (x : Row) (a : Int) (k : Nat) :=
  release x a k ∧ ∀ j<k,¬release x a j

/-- All possible four-bit prefixes during a single wait. -/
def standby : Nat → Nat
  | 0 => 0x100
  | 1 => 0x1000
  | 2 => 0x40
  | 3 => 0x404
  | 4 => 0x8880
  | 5 => 0x202
  | 6 => 0x4404
  | 7 => 0x8888
  | 8 => 0x2222
  | 9 => 0x5414
  | 10 => 0xc8c8
  | 11 => 0x1515
  | _ => 0

private theorem wait : ∀ t : Fin 11,
    Valid (47+39*↑t.val) false 4 (standby t.val) (standby (t.val+1)) := by
  decide +kernel

variable {x : Row} {a : Int} {n k : Nat}

theorem Armed.prefix (h : Armed x a) (t : Nat) (b : t≤11) :
    Band (run x t) a (47+39*↑t) 4 (standby t) := by
  induction t with
  | zero =>
    refine ⟨h.1,?_⟩
    rw [run,h.2]
    decide
  | succ t ih =>
    have u := (ih (by omega)).next (wait ⟨t,by omega⟩)
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show (47:Int)+39*↑t+39=47+39*↑(t+1:Nat) by omega] at u
    exact u

theorem Armed.rearmed (h : Armed x a) (b : word (run x 11) a 4=8) :
    Armed (run x 11) a := ⟨(h.prefix 11 (by decide)).1.phase (by decide),b⟩

private theorem send (s : Band x a 47 4 (standby 11))
    (b : word x a 4≠8) : Wave x a 0 := by
  have z : ∀ v : Fin 32,(standby 11).testBit (v.val%16)=true →
      v.val%16≠8 → (flight 0).testBit v.val=true := by decide +kernel
  rw [Wave,show center a 0=a by unfold center;omega]
  have g : word x a 5%16=word x a 4 := crop ..
  exact ⟨s.1,z ⟨word x a 5,short ..⟩ (by rw [g];exact s.2) (by rw [g];exact b)⟩

theorem Armed.emitted (h : Armed x a) (b : word (run x 11) a 4≠8) :
    Wave (run x 11) a 0 :=
  send ((h.prefix 11 (by decide)).phase (by decide)) b

theorem Armed.hold (h : Armed x a) (b : ∀ j≤k,¬release x a j) :
    Armed (run x (11*k)) a := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have w := b (k+1) (by omega)
    unfold release at w
    rw [Nat.mul_succ,run_add] at w ⊢
    exact (ih (fun j hj => b j (by omega))).rearmed (Classical.byContradiction w)

theorem Armed.start (h : Armed x a) (b : onset x a k) :
    Wave (run x (11*k)) a 0 := by
  cases k with
  | zero => exact False.elim (b.1 h.2)
  | succ k =>
    have u := h.hold (k:=k) (fun j hj => b.2 j (by omega))
    have v := b.1
    rw [release,Nat.mul_succ,run_add] at v
    rw [Nat.mul_succ,run_add]
    exact u.emitted v

theorem Armed.quiet (h : Armed x (site n)) (t : Nat)
    (b : ∀ j≤t/11,¬release x (site n) j) : ¬lit (run x t) := by
  have z := ((h.hold b).prefix (t%11) (by omega)).1
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at z
  exact z.quiet (by unfold site;omega) (by unfold site;omega)

theorem Armed.report (h : Armed x (site n)) (b : onset x (site n) k) :
    first x (11*k+flightTime n) := by
  apply first.shift
  · exact (h.start b).signal (by omega)
  intro t ht
  exact h.quiet t (fun j hj => b.2 _ (by omega))

theorem earliest (h : ∃ k,release x a k) : ∃ k,onset x a k := by
  obtain ⟨k,h⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases g : ∃ j,j<k ∧ release x a j
    · obtain ⟨j,r,f⟩ := g
      exact ih j r f
    exact ⟨k,h,fun j hj c => g ⟨j,hj,c⟩⟩

theorem Armed.detector (h : Armed x (site n)) :
    rings x ↔ ∃ k,release x (site n) k := by
  constructor
  · rintro ⟨t,e⟩
    apply Classical.byContradiction
    intro b
    exact h.quiet t (fun j _ c => b ⟨j,c⟩) e
  intro b
  obtain ⟨k,g⟩ := earliest b
  exact (h.report g).rings

theorem Armed.exact (h : Armed x (site n)) (t : Nat) :
    first x t ↔ ∃ k,onset x (site n) k ∧ t=11*k+flightTime n := by
  constructor
  · intro e
    obtain ⟨k,b⟩ := earliest (h.detector.mp e.rings)
    exact ⟨k,b,e.unique (h.report b)⟩
  rintro ⟨k,b,rfl⟩
  exact h.report b

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare
