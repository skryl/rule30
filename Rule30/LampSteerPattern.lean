import Rule30.LampSteerReturn

/-!
A literal five-cell stationary alarm. Both paths meet it on the same
row of five sites regardless of every bit behind the returning marker.
-/
namespace Rule30.LampSteer
open Packet Plan.Packed Quick.Seven.Library.Steer
open Quick.Seven.Library.Steer.Motor
open Quick.Seven.Library.Steer.Motor.Signal
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def pattern : Detector := ⟨-7,[true,false,true,false,true],by decide⟩

variable {x : Row} {j : Int} {w : Nat}

theorem pattern_iff : pattern.fires x ↔ Has x (-7) 5 21 := by
  constructor
  · intro f i hi
    have p := f ⟨i,hi⟩
    have s : ∀ i : Fin 5, (21:Nat).testBit i.val=pattern.pattern.get i := by decide
    exact (s ⟨i,hi⟩).trans p.symm
  intro h i
  have s : ∀ i : Fin 5, (21:Nat).testBit i.val=pattern.pattern.get i := by decide
  exact (h i.val i.isLt).symm.trans (s i)

theorem intact (u : Int) (p : ∀ i≤-3, x i=wall u i) : ¬pattern.fires x := by
  have missing : ∀ r : Fin 137,
      ¬∀ k : Fin 5, (21:Nat).testBit k.val=base (↑r.val+↑k.val) := by decide +kernel
  intro e
  apply missing ⟨((-7-u)%137).toNat,by omega⟩
  intro k
  have a := pattern_iff.mp e k.val k.isLt
  rw [p _ (by omega),wall] at a
  unfold base at a ⊢
  change (21:Nat).testBit k.val=plate.testBit ((↑((-7-u)%137).toNat+↑k.val:Int)%137).toNat
  rwa [show (↑((-7-u)%137).toNat+↑k.val:Int)%137=(-7+↑k.val-u)%137 by omega]

theorem sound (h : Ready x j w) (far : 19≤j) (out : pattern.eventually x) : heard x := by
  obtain ⟨t,f⟩ := out
  apply (exactSignal h far).mpr
  apply (Motor.correct h far).mpr
  apply Classical.byContradiction
  intro no
  apply intact (j+25*↑t) _ f
  intro i l
  rw [←run_wall]
  exact untouched (fun a _ => h.head.rail a (by omega))
    (fun a _ e => no ⟨a,e⟩) i (by omega)

private theorem start {n a : Nat} (h : Present x j false)
    (table : ∀ i : Fin n, a.testBit i.val=base (↑i.val-↑n)) :
    Has x (j-↑n) (n+4) (join 1 n a 8) := by
  have lo : Has x (j-↑n) n a := by
    intro i hi
    rw [h.below _ (by omega),wall,show j-↑n+↑i-j=↑i-↑n by omega]
    exact table ⟨i,hi⟩
  have hi : Has x (j-↑n+↑n) 4 8 := by
    rw [Int.sub_add_cancel]
    exact h.window
  exact lo.append hi

private theorem first (h : Present x 18 false) : pattern.fires (run x 44) := by
  have r := start (n:=69) (a:=0x616731d99ced27739) h (by decide +kernel)
  have a := Cone.sound (t:=22) (m:=40) r (by decide +kernel)
  have b := Cone.sound (t:=22) (m:=5) a (by decide +kernel)
  rw [←run_add] at b
  exact pattern_iff.mpr (b.replace (by decide) (by decide))

private theorem second (h : Present x 5 false) : pattern.fires (run x 27) := by
  have r := start (n:=39) (a:=0x1859cc7667) h (by decide +kernel)
  have a := Cone.sound (t:=11) (m:=27) r (by decide +kernel)
  have b := Cone.sound (t:=16) (m:=5) a (by decide +kernel)
  rw [←run_add] at b
  exact pattern_iff.mpr (b.replace (by decide) (by decide))

theorem shortReturn (h : Ready x 49 w) (on : w%128=83) :
    pattern.fires (run x 251) := by
  rw [show (251:Nat)=142+65+44 by decide,run_add,run_add]
  exact first ((west h on).repeat 1)

theorem longReturn (h : Ready x 55 w) (on : w%128=83) :
    pattern.fires (run x 299) := by
  rw [show (299:Nat)=142+130+27 by decide,run_add,run_add]
  exact second ((west h on).repeat 2)

end Rule30.LampSteer
