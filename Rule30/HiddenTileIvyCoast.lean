import Rule30.HiddenTileIvyPrime

/-! One extra common column during each ten-tick leg. This
allows the same receiver to distinguish consecutive phases. -/
namespace Rule30.HiddenTile.Ivy
open Rotor.Front.Pair.Compass (stock bit Lane Leg Aligned)
open Ruler (frame)
open Plan.Packed (pack pack_lt pack_bit join)

def Secure (x : Row) (t n : Nat) (b : Int) :=
  ∀u,u<n → ∀j,j<b+3 → frame x u j=stock (t+u) j

set_option maxHeartbeats 4000000 in
private theorem table : ∀z : Fin 128,∀u : Fin 10,
    (Packet.evolve (join 1 14 9043 z.val) u.val).testBit 2=bit (83+11*u.val) := by
  decide +kernel

variable {x : Row} {t : Nat} {b : Int}

theorem third (h : Lane .right x t b) {u : Nat} (lu : u<10) :
    frame x u (b-9+2)=stock (t+u) (b-9+2) := by
  have c := Leg.entry (l:=.stayRight) h
  have a : Packet.Has x (b-9) 14 9043 := fun i l => (c.1 i l).symm
  let high := fun i : Nat => x (b-9+↑(14:Nat)+↑i)
  have e : Packet.Has x (b-9+↑(14:Nat)) 7 (pack high 7) :=
    fun i l => by simp [pack_bit,l,high]
  have f := (a.append e).after (m:=3) u (by omega) 2 (by decide)
  have g := table ⟨_,pack_lt high 7⟩ ⟨u,lu⟩
  have q := h.1
  dsimp only at g
  unfold Aligned at q
  change _=90 at q
  rw [frame,show b-9+2+↑u=b-9+↑u+↑(2:Nat) by omega,←f,g,stock]
  apply bit.same
  omega

theorem secure (h : Lane .right x t b) (n : Nat) : Secure x t (10*n) (b-9*n) := by
  induction n with
  | zero => intro u l;omega
  | succ n ih =>
    intro u l j v
    by_cases q : u<10*n
    · exact ih _ q _ (by omega)
    let k := u-10*n
    have z : k<10 ∧ u=10*n+k := by unfold k;omega
    have a := (h.right n).1
    rw [z.2,Ruler.add,←Nat.add_assoc]
    by_cases w : j<b-9*n-9+2
    · exact (a.right 1).2 _ z.1 _ (by omega)
    rw [show j=b-9*n-9+2 by omega]
    exact third a z.1

theorem reached (h : Lane .right x t b) (j : Int) (l : j≤b+4) :
    x j=(if j=b+3 then false else stock t j) := by
  by_cases u : j<b
  · rw [if_neg (by omega),h.early _ u]
  have q := h.1
  unfold Aligned at q
  change _=90 at q
  let k := (j-b).toNat
  have e : j=b+↑k := by unfold k;omega
  rw [e,h.2.1.1 k (by change k<5;omega),stock,bit.same (j:=90+↑k) (by omega)]
  simp only [show b+↑k=b+3 ↔ k=3 by omega]
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with r|r|r|r|r <;> rw [r] <;> decide

end Rule30.HiddenTile.Ivy
