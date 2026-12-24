import Rule30.CouplerStripeQuartetSignalModel

/-! The finite labels include a decreasing count for the transient
states. A periodic path can only use recurrent labels. -/
namespace Rule30.WriteChain.Quartet.Signal
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Path (f : Nat → Frame) (P : Nat) : Prop where
  turn : ∀t,∃q,f (t+1)=step (f t) q
  mirror : ∀t,f (t+P)=(f t).swap

variable {d : Data} {f g : Nat → Frame} {P : Nat}

theorem Path.cycle (h : Path f P) (t : Nat) : f (t+P+P)=f t := by
  rw [h.mirror,h.mirror]
  rfl

theorem Path.active (h : Path f P) (l : 0<P) (e : d.Known) (t : Nat) :
    d.label (f t)<171 := by
  apply Nat.lt_of_not_ge
  intro bad
  have lower (n : Nat) : d.label (f (t+1+n))<d.label (f t) := by
    induction n with
    | zero =>
      obtain ⟨q,a⟩ := h.turn t
      rw [Nat.add_zero,a]
      exact (e (f t).1 (f t).2 q).2 bad
    | succ n ih =>
      obtain ⟨q,a⟩ := h.turn (t+1+n)
      rw [←Nat.add_assoc,a]
      have z : d.Encodes (f (t+1+n)) q := e _ _ _
      rcases Nat.lt_or_ge (d.label (f (t+1+n))) 171 with m|m
      · exact Nat.lt_of_lt_of_le (z.1 m).1 bad
      exact Nat.lt_trans (z.2 m) ih
  have a := lower (P+P-1)
  rw [show t+1+(P+P-1)=t+P+P by omega,h.cycle] at a
  omega

theorem Path.records (h : Path f P) (l : 0<P) (e : d.Known) (t : Nat) :
    let i := d.label (f t)
    d.left i≠d.right i ∧ d.bits i=read (f t) ∧ d.rev i=d.label (f t).swap ∧
      ∃q,d.hop i q=d.label (f (t+1)) := by
  obtain ⟨q,z⟩ := h.turn t
  have b : d.Encodes (f t) q := e _ _ _
  obtain ⟨_,a,c,f',g⟩ := b.1 (h.active l e t)
  exact ⟨a,c,f',q,by rw [z];exact g⟩

def Ranked (d : Data) := ∀i j : Nat,i<171 → j<171 → d.Constrains i j
def Related (f g : Nat → Frame) (v : Nat) :=
  ∀t,(read (f t) ^^^ read (g t))=v

theorem Related.record {v : Nat} (c : Related f g v)
    (h : Path f P) (a : Path g P) (l : 0<P) (e : d.Known) (t : Nat) :
    d.track (d.label (f t)) (d.label (g t))=v := by
  rw [Data.track,(h.records l e t).2.1,(a.records l e t).2.1]
  exact c t

end Rule30.WriteChain.Quartet.Signal
