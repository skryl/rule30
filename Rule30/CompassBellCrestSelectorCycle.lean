import Rule30.CompassBellCrestSelectorCell

namespace Rule30.HiddenTile.Selector
open Ruler (frame)

def idle (a b : Bool) : Nat → Nat
  | 0 => word a b false
  | t+1 => tick (2^30*(clock false t%4)+idle a b t)%2^30

def layer (a b : Bool) (t : Nat) := idle a b (t%34)

set_option maxHeartbeats 4000000 in
theorem period : ∀a b,∀t : Fin 34,
    layer a b t.val<2^30 ∧
    tick (2^30*(clock false t.val%4)+layer a b t.val)%2^30=layer a b (t.val+1) := by
  decide +kernel

theorem states : ∀a b (s : Bool),layer a b (17*s.toNat)=word a b s := by decide +kernel

theorem asleep : ∀a b (s : Bool),(layer a b (17*s.toNat+31)).testBit 0=false := by
  decide +kernel

theorem cycles (a b : Bool) (t : Nat) :
    layer a b t<2^30 ∧ tick (2^30*(clock false t%4)+layer a b t)%2^30=layer a b (t+1) := by
  have z := period a b ⟨t%34,by omega⟩
  simp only [layer,clock] at z ⊢
  rw [Nat.mod_mod,show t%34%17=t%17 by omega,show (t%34+1)%34=(t+1)%34 by omega] at z
  exact z

variable {x : Row} {j : Int} {n φ : Nat} {a b : Bool}

def Waiting (x : Row) (j : Int) (φ n : Nat) :=
  ∀ t<n,Strip (frame x t) (j+30) 2 (clock false (φ+t)%4)

theorem persisted (f : Strip x j 30 (layer a b φ)) (g : Waiting x j φ n) :
    Strip (frame x n) j 30 (layer a b (φ+n)) := by
  induction n with
  | zero => rw [Ruler.origin,Nat.add_zero];exact f
  | succ n ih =>
    have l := ih (fun t h => g t (by omega))
    have y := g n (by omega)
    have v := Pace.join (j:=j+30) (l:=30) (by
      rw [show j+30-↑(30:Nat)=j by omega];exact l) y (cycles a b (φ+n)).1
    rw [show j+30-↑(30:Nat)=j by omega] at v
    rw [←Nat.add_assoc]
    exact v.next.trim (by decide) (cycles _ _ _).2

theorem selected {s : Bool} (f : Strip x j 30 (layer a b φ)) (g : Waiting x j φ n)
    (h : (φ+n)%34=17*s.toNat) (e : Pace.seam.On (frame x n) (j+30)) :
    Contact (frame x n) j a b s := by
  have z := persisted f g
  have q := states a b s
  rw [layer,Nat.mod_eq_of_lt (show 17*s.toNat<34 by cases s <;> decide)] at q
  rw [layer,h,q] at z
  exact ⟨z,e⟩

theorem quiet {s : Bool} (f : Strip x j 30 (layer a b φ)) (g : Waiting x j φ (n+31))
    (h : (φ+n)%34=17*s.toNat) : frame x (n+31) j=false := by
  have z := persisted f g 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero,←Nat.add_assoc,layer,←Nat.mod_add_mod,h] at z
  exact z.trans (asleep a b s)

end Rule30.HiddenTile.Selector
