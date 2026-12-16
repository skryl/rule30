import Rule30.DoubleRelayBobbinTrackLatchJitterAdjacent

/-! The same adjacent-gap normalizer covers both clocks. In strobe
mode it also reconstructs the actual earlier raw head, on each gap,
without knowing the number of commands between the retained dates. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def dates (s : Bool) (p : CTS.Program) (w : Word) :=
  if s then Strobe.received p w else Interval.received p w

def rebuilt (s : Bool) (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => rebuilt s g i+gap s g i

def hits (s : Bool) (g : Nat → Nat) :=
  if s then Strobe.Guard.hits (rebuilt s g) else Interval.Cache.hits (rebuilt s g)

variable {P v : Word} {H : Prop} {p : CTS.Program} {w : Word}
variable {s : Bool} {r f g : Nat → Nat} {a e : Nat}

theorem probe (live : ∀i,line p w i≠[]) (wide : ∀i,5≤(line p w i).length)
    (b : ∀i,r i<r (i+1)) (a e i : Nat) :
    let f := dates true p w r a e
    high (f (i+1)-f i)=(line p w (r i)).headD false ∧
      (next (f (i+1)-f i)=true ↔ r (i+1)=r i+1) := by
  simp only [dates,if_true,Strobe.Cache.compare p w b a e (Nat.le_refl i)]
  exact identifies live (wide _) (b i) e

theorem valid (h : Emitter P v H) (b : ∀i,r i<r (i+1)) (s : Bool) (a e : Nat) :
    Valid s (table P) r e (dates s (table P) (Weave.input v) r a e) := by
  have l : ∀k,line (table P) (Weave.input v) k≠[] := h.ongoing
  refine ⟨minimum P,b,?_⟩
  intro i
  cases s
  · exact Jitter.signal l b a e (Nat.le_refl i)
  rw [shift,if_pos rfl,(probe l (Strobe.width h) b a e i).1]
  exact Read.signal l b a e (Nat.le_refl i)

theorem observed (h : Emitter P v H) (b : ∀i,r i<r (i+1))
    (u : Accurate true (table P) r e (dates true (table P) (Weave.input v) r a e) g)
    (i : Nat) :
    high (gap true g i)=(line (table P) (Weave.input v) (r i)).headD false ∧
      (next (gap true g i)=true ↔ r (i+1)=r i+1) := by
  rw [recovered (valid h b true a e) u]
  exact probe h.ongoing (Strobe.width h) b a e i

theorem reconstruct (h : Valid s p r e f) (u : Accurate s p r e f g) (i : Nat) :
    f 0+rebuilt s g i=f i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨m,x⟩ := h.signal i
    rw [rebuilt,←Nat.add_assoc,ih,recovered h u,Nat.add_sub_of_le (by omega)]

theorem exact (h : Emitter P v H) (b : ∀i,r i<r (i+1))
    (u : Accurate s (table P) r e (dates s (table P) (Weave.input v) r a e) g) :
    rebuilt s g=dates s (table P) (Weave.input v) r 0 e := by
  funext i
  have z := reconstruct (valid h b s a e) u i
  cases s <;> simp only [dates,if_true,Bool.false_eq_true,if_false,
    Interval.received,Strobe.received,Nat.sub_self,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at z ⊢
  all_goals exact Nat.add_left_cancel z

theorem detects (h : Emitter P v H) (b : ∀i,r i<r (i+1))
    (u : Accurate s (table P) r e (dates s (table P) (Weave.input v) r a e) g)
    (m : Nat) : (∃i,m≤i ∧ hits s g i=true) ↔ H := by
  rw [hits,exact h b u]
  cases s
  · exact Interval.Cache.detects h b 0 e m
  exact Strobe.Guard.detects h b 0 e m

theorem windows (h : Emitter P v H) (b : ∀i,r i<r (i+1))
    (u : Accurate s (table P) r e (dates s (table P) (Weave.input v) r a e) g) (x : H) :
    ∃m,∀i,m≤i → ∃k,i≤k ∧ k<i+20 ∧ hits s g k=true := by
  rw [hits,exact h b u]
  cases s
  · exact Interval.Cache.windows h b 0 e x
  exact Strobe.Guard.windows h b 0 e x

end Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent
