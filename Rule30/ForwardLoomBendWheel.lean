import Rule30.ForwardLoomBendPatch

/-! A second receiver at the stationary intake. Its stored bit is
the previous queue item. The new bit is active low. At the next
packet the old bit survives and the new one has overwritten its
old site. The entire receiver, including the old bit, can itself
be regenerated from a four-state packet. -/
namespace Rule30.ForwardLoom.Bend.Wheel
open HiddenTile Ruler
open HiddenTile.Fir (view)
open HiddenTile.Willow (Slot pair encode older newer)
open HiddenTile.Relay (play)
open HiddenTile.Cascade (set)
open Two.Feedback.Five (Held packet)

def word (q : Bool) := if q then 0x3f06bc else 0xb06bc
def bars (t : Nat) := (0x3998ec >>> (2*t))%4
def lower (y : Row) := Restart.under bars 0 11 y
def Dock (x : Row) (q : Bool) (y : Row) :=
  (∀ j, j< -11 → x j=lower y j) ∧ Strip x (-11) 23 (word q)

variable {x y : Row} {q : Bool} {i : Slot}

theorem Dock.old (g : Dock x q y) : x 7=q := by
  have h := g.2 18 (by decide)
  cases q <;> exact h

theorem Dock.modify (g : Dock x q y) (v : Bool) : Dock (set x 12 v) q y := by
  constructor
  · intro j l
    rw [Cascade.set,if_neg (by omega),g.1 _ l]
  intro k l
  rw [Cascade.set,if_neg (by omega),g.2 k l]

set_option maxHeartbeats 4000000 in
private theorem result : ∀ q,∀ z : Fin 128,
    (play (2^23*z.val+word q) 11)%2^8=packet (encode (pair q (!z.val.testBit 0))) := by
  decide +kernel

private theorem shared : ∀ q, ∀ t : Fin 11,(play (word q) t.val)%2^2=bars t.val := by
  decide +kernel

theorem Dock.receive (g : Dock x q y) :
    Held (run x 11) y (encode (pair q (!x 12))) := by
  constructor
  · apply Restart.realized (x:=x) (t:=0) (d:=11) (c:=bars) (j:=0) (y:=y)
    · exact g.1
    intro t l
    rw [Nat.zero_add]
    exact (Relay.evolve g.2 t).trim (by omega) (shared q ⟨t,l⟩)
  have l : word q<2^23 := by cases q <;> decide
  obtain ⟨z,h⟩ := whole g.2 l 7
  have e := h 23 (by decide)
  rw [Nat.testBit_two_pow_mul_add _ l,if_neg (by decide)] at e
  change x 12=z.val.testBit 0 at e
  rw [e]
  have v : Strip (run x 11) 0 8 (packet (encode (pair q (!z.val.testBit 0)))) :=
    (evolved h 11).trim (by decide) (result q z)
  intro k hk
  exact (v _ hk).symm

theorem Dock.changed (g : Dock x q y) (v : Bool) :
    Held (run (set x 12 (!v)) 11) y (encode (pair q v)) := by
  have h := (g.modify (!v)).receive
  rwa [show Cascade.set x 12 (!v) 12=(!v) by simp [Cascade.set],Bool.not_not] at h

def guide := 0x38b5a
def lead (t : Nat) := (play guide t)%4
def inject (i : Slot) : Slot := i+2
def entry (y : Row) : Row := fun j =>
  if j< -30 then Restart.under lead (-22) 8 (view (lower y) 11) j
  else guide.testBit (j+30).toNat
def Emitting (x : Row) (i : Slot) (y : Row) :=
  Held x (entry y) (encode (inject i))
def delivery (x : Row) := view (run x 8) (-11)

theorem Emitting.start (g : Emitting x i y) :
    Strip x (-30) 38 (2^30 * packet (encode (inject i)) + guide) := by
  intro k l
  rw [Nat.testBit_two_pow_mul_add _ (by decide : guide<2^30)]
  split
  · rw [g.base _ (by omega),entry,if_neg (by omega),show ((-30:Int)+↑k+30).toNat=k by omega]
  rw [show (-30:Int)+↑k=0+↑(k-30:Nat) by omega]
  exact (g.data _ (by omega)).symm

private theorem convert : ∀ i : Slot, ∀ z : Fin 4,
    (play (2^38*z.val+(2^30 * packet (encode (inject i)) + guide)) 8)%2^24=
      2^23*(!newer i).toNat+word (older i) := by decide +kernel

theorem Emitting.output (g : Emitting x i y) :
    Dock (delivery x) (older i) y ∧ delivery x 12=(!newer i) := by
  have a := g.start
  have l : 2^30 * packet (encode (inject i)) + guide < 2^38 :=
    (by decide : ∀ s : Slot,2^30 * packet (encode (inject s)) + guide < 2^38) i
  obtain ⟨z,h⟩ := whole a l 2
  have d : Strip (run x 8) (-22) 24 (2^23*(!newer i).toNat+word (older i)) :=
    (evolved h 8).trim (by decide) (convert i z)
  have r : word (older i)<2^23 :=
    (by decide : ∀ s : Slot,word (older s)<2^23) i
  refine ⟨⟨?_,?_⟩,?_⟩
  · have b : Strip x (-30) 30 guide := by
      intro k hk
      rw [a k (by omega),Nat.testBit_two_pow_mul_add _ (by decide : guide<2^30),if_pos hk]
    have f := Restart.realized (x:=x) (t:=0) (j:= -22) (d:=8) (c:=lead)
      (y:=view (lower y) 11)
      (fun j m => by rw [run,g.base _ (by omega),entry,if_pos (by omega)])
      (fun t m => by
        rw [Nat.zero_add]
        exact (Relay.evolve b t).trim (by omega) rfl)
    intro j m
    have u := f (-11+j) (by omega)
    rw [Nat.zero_add,view,show (11:Int)+(-11+j)=j by omega] at u
    exact u
  · intro k hk
    rw [delivery,view,show (-11:Int)+(-11+↑k)= -22+↑k by omega,d k (by omega),
      Nat.testBit_two_pow_mul_add _ r,if_pos hk]
  have e := d 23 (by decide)
  rw [Nat.testBit_two_pow_mul_add _ r,if_neg (by decide)] at e
  cases h' : newer i <;> rw [h'] at e <;> exact e

end Rule30.ForwardLoom.Bend.Wheel
