import Rule30.CompassBellCrestSelectorNextCell

namespace Rule30.HiddenTile.Selector.Next
open Ruler (frame)

def idle (a b c d : Bool) : Nat → Nat
  | 0 => word a b c d false
  | t+1 => tick (2^49*(clock false t%4)+idle a b c d t)%2^49

def layer (a b c d : Bool) (t : Nat) := idle a b c d (t%34)

set_option maxHeartbeats 12000000 in
theorem period : ∀a b c d,∀t : Fin 34,
    layer a b c d t.val<2^49 ∧
    tick (2^49*(clock false t.val%4)+layer a b c d t.val)%2^49=
      layer a b c d (t.val+1) := by decide +kernel

theorem states : ∀a b c d (s : Bool),idle a b c d (17*s.toNat)=word a b c d s :=
  by decide +kernel

theorem asleep : ∀a b c d (s : Bool),
    (layer a b c d (17*s.toNat+43)).testBit 2=(a && b) := by decide +kernel

theorem cycles (a b c d : Bool) (t : Nat) :
    layer a b c d t<2^49 ∧
    tick (2^49*(clock false t%4)+layer a b c d t)%2^49=layer a b c d (t+1) := by
  have z := period a b c d ⟨t%34,by omega⟩
  simp only [layer,clock] at z ⊢
  rw [Nat.mod_mod,show t%34%17=t%17 by omega,show (t%34+1)%34=(t+1)%34 by omega] at z
  exact z

variable {x : Row} {n φ : Nat} {a b c d s : Bool}

theorem persisted (f : Strip x (-19) 49 (layer a b c d φ)) (g : Waiting x 0 φ n) :
    Strip (frame x n) (-19) 49 (layer a b c d (φ+n)) := by
  induction n with
  | zero => rw [Ruler.origin,Nat.add_zero];exact f
  | succ n ih =>
    have l := ih (fun t h => g t (by omega))
    have v := Pace.join (l:=49) l (g n (by omega)) (cycles a b c d (φ+n)).1
    rw [←Nat.add_assoc]
    exact v.next.trim (by decide) (cycles _ _ _ _ _).2

theorem selected (f : Strip x (-19) 49 (layer a b c d φ)) (g : Waiting x 0 φ n)
    (h : (φ+n)%34=17*s.toNat) (e : Pace.seam.On (frame x n) 30) :
    Contact (frame x n) (-19) a b c d s := by
  have z := persisted f g
  rw [layer,h,states] at z
  exact ⟨z,e⟩

theorem quiet (f : Strip x (-19) 49 (layer a b c d φ)) (g : Waiting x 0 φ (n+43))
    (h : (φ+n)%34=17*s.toNat) : frame x (n+43) (-17)=(a && b) := by
  have z := persisted f g 2 (by decide)
  rw [←Nat.add_assoc,layer,←Nat.mod_add_mod,h] at z
  exact z.trans (asleep a b c d s)

end Rule30.HiddenTile.Selector.Next
