import Rule30.CouplerStripeQuartetSignalConstant

/-! A pair of snapshots always receives opposite input bits. They
exchange again after a half-period, provided the half-period is even. -/
namespace Rule30.WriteChain.Quartet.Signal
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def frame (f : Nat → Block) (P i : Nat) : Frame :=
  if i%2=0 then (f i,f (i+P)) else (f (i+P),f i)

structure Driven (f : Nat → Block) (q : Nat → Bool) (P : Nat) : Prop where
  next : ∀i,f (i+1)=shift (f i) (q i)
  flips : ∀i,q (i+P)=(!q i)
  cycle : ∀i,f (i+P+P)=f i

variable {f g : Nat → Block} {q r : Nat → Bool} {P : Nat}

def phase (i : Nat) (q : Bool) := if i%2=0 then q else !q

theorem Driven.route (a : Driven f q P) (t : Nat) :
    frame f P (t+1)=step (frame f P t) (phase t (q t)) := by
  unfold frame phase
  rw [show t+1+P=t+P+1 by omega,a.next,a.next,a.flips]
  by_cases l : t%2=0
  · rw [if_pos l,if_neg (by omega),if_pos l]
    rfl
  rw [if_neg l,if_pos (by omega),if_neg l,step]
  simp only [Bool.not_not]

theorem Driven.path (a : Driven f q P) (e : P%2=0) : Path (frame f P) P := by
  refine ⟨fun t => ⟨_,a.route t⟩,?_⟩
  intro t
  unfold frame
  rw [a.cycle]
  by_cases l : t%2=0
  · rw [if_pos l,if_pos (by omega)];rfl
  rw [if_neg l,if_neg (by omega)];rfl

def output (a : Block) := a.val.testBit 5

theorem observed (a : Block) : a.val/32=(output a).toNat := by decide +revert +kernel

theorem Driven.nextLabel {d : Data} (a : Driven f q P)
    (l : 0<P) (e : P%2=0) (k : d.Known) (i : Nat) :
    d.hop (d.label (frame f P i)) (phase i (q i))=d.label (frame f P (i+1)) := by
  rw [a.route]
  have p : d.Encodes (frame f P i) (phase i (q i)) := k _ _ _
  exact (p.1 ((a.path e).active l k i)).2.2.2.2

theorem uniqueAction {d : Data} {i : Nat} (a : d.left i≠d.right i)
    (p q : Bool) (h : d.hop i p=d.hop i q) : p=q := by
  cases p <;> cases q
  · rfl
  · exact False.elim (a h)
  · exact False.elim (a h.symm)
  rfl

theorem fixed {v : Bool} (s : ∀t,(output (f t) ^^ output (g t))=v) (P : Nat) :
    Related (frame f P) (frame g P) (if v then 3 else 0) := by
  have bit (a b c d z : Bool) (l : (a ^^ c)=z) (h : (b ^^ d)=z) :
      ((2*a.toNat+b.toNat) ^^^ (2*c.toNat+d.toNat))=(if z then 3 else 0) := by
    decide +revert +kernel
  intro t
  unfold frame read
  split
  · simp only [observed]
    exact bit _ _ _ _ _ (s t) (s (t+P))
  simp only [observed]
  exact bit _ _ _ _ _ (s (t+P)) (s t)

theorem decode {d : Data} (a : Driven f q P) (b : Driven g r P)
    (l : 0<P) (e : P%2=0) (k : d.Known) (z : Ranked d)
    (v : Bool) (s : ∀t,(output (f t) ^^ output (g t))=v) (i : Nat) : q i=r i := by
  have same := (fixed s P).agree (by cases v <;> simp) (a.path e) (b.path e) l k z
  have h := a.nextLabel l e k i
  rw [same i,same (i+1),←b.nextLabel l e k] at h
  have m := uniqueAction ((b.path e).records l k i).1 _ _ h
  unfold phase at m
  split at m
  · exact m
  exact Bool.not_inj m

end Rule30.WriteChain.Quartet.Signal
