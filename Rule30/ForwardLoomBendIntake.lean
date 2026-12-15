import Rule30.ForwardLoomBendRelay
import Rule30.HiddenTileWillowPair
import Rule30.HiddenTileRestartInverse
import Rule30.HiddenTileFirCore

/-! A 23-site receiver. At its eastern edge an unconstrained bit is
accepted. Eleven ticks later a complete Willow packet carries the
old bit and the new one. Both bits can be replaced independently. -/
namespace Rule30.ForwardLoom.Bend.Intake
open HiddenTile Ruler
open HiddenTile.Relay (play)
open HiddenTile.Fir (view)
open HiddenTile.Willow (pair encode)
open Two.Feedback.Five (Held packet)
open HiddenTile.Cascade (set)

def word (q : Bool) := if q then 0x300df5 else 0x340df5
def bars (t : Nat) := (0x399999 >>> (2*t))%4
def stage (q : Bool) (y : Row) : Row := fun j =>
  if j< -31 then Restart.under bars (-20) 11 (view y 20) j
  else (word q).testBit (j+31).toNat
def Armed (x : Row) (q : Bool) (y : Row) := ∀ j, j< -8 → x j=stage q y j
def catchAt (x : Row) := view (run x 11) (-20)

variable {x y : Row} {q : Bool}

theorem Armed.strip (g : Armed x q y) : Strip x (-31) 23 (word q) := by
  intro i hi
  rw [g _ (by omega),stage,if_neg (by omega),show ((-31:Int)+↑i+31).toNat=i by omega]

theorem Armed.first (g : Armed x q y) : x (-13)=(!q) := by
  have a := g.strip 18 (by decide)
  cases q <;> exact a

theorem Armed.firstEdit (g : Armed x q y) (u : Bool) :
    Armed (set x (-13) (!u)) u y := by
  intro j l
  rw [Cascade.set]
  split
  · subst j
    cases u <;> rfl
  rw [g _ l,stage,stage]
  split
  · rfl
  have a : ∀ b c : Bool,∀ k : Fin 23,k.val≠18 →
      (word b).testBit k.val=(word c).testBit k.val := by decide +kernel
  exact a q u ⟨(j+31).toNat,by omega⟩ (by dsimp;omega)

theorem Armed.secondEdit (g : Armed x q y) (u : Bool) : Armed (set x (-8) u) q y := by
  intro j l
  rw [Cascade.set,if_neg (by omega),g _ l]

def raw (q : Bool) (z : Nat) := 2^23*z+word q

set_option maxHeartbeats 4000000 in
private theorem result : ∀ q, ∀ z : Fin 128,
    (play (raw q z.val) 11)%2^8=packet (encode (pair q (z.val.testBit 0))) := by
  decide +kernel

private theorem shared : ∀ q, ∀ t : Fin 11,(play (word q) t.val)%2^2=bars t.val := by
  decide +kernel

theorem Armed.guard (g : Armed x q y) (t : Nat) (l : t<11) :
    Strip (frame x t) (-31) 2 (bars t) :=
  (Relay.evolve g.strip t).trim (by omega) (shared q ⟨t,l⟩)

theorem Armed.receive (g : Armed x q y) :
    Held (catchAt x) y (encode (pair q (x (-8)))) := by
  constructor
  · intro i hi
    have a := Restart.realized (x:=x) (t:=0) (c:=bars) (d:=11) (j:= -20) (y:=view y 20)
      (fun j l => by rw [run,g _ (by omega),stage,if_pos (by omega)]) (fun t l => by
        rw [Nat.zero_add];exact g.guard t l) (-20+i) (by omega)
    rw [Nat.zero_add,view,show (20:Int)+(-20+i)=i by omega] at a
    exact a
  have l : word q<2^23 := by cases q <;> decide
  obtain ⟨z,h⟩ := whole g.strip l 7
  have e := h 23 (by decide)
  rw [Nat.testBit_two_pow_mul_add _ l,if_neg (by decide)] at e
  change x (-8)=z.val.testBit 0 at e
  rw [e]
  have v : Strip (run x 11) (-20) 8 (packet (encode (pair q (z.val.testBit 0)))) :=
    (evolved h 11).trim (by decide) (result q z)
  intro i hi
  rw [catchAt,view,Int.zero_add,v _ hi]

theorem Armed.edit (g : Armed x q y) (u v : Bool) :
    Held (catchAt (set (set x (-13) (!u)) (-8) v)) y (encode (pair u v)) := by
  have a := ((g.firstEdit u).secondEdit v).receive
  rwa [show set (set x (-13) (!u)) (-8) v (-8)=v by simp [Cascade.set]] at a

end Rule30.ForwardLoom.Bend.Intake
