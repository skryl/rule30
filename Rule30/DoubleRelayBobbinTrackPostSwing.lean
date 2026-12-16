import Rule30.QuickLibrarySteerSignal
import Rule30.Center
import Rule30.HiddenTileFirCore

/-! A comparison at two dates, independent of the phase of the 137-cell wall.
A westbound marker violates the comparison for every eastern continuation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Swing
open Quick.Seven.Library
open Quick.Seven.Library.Steer (Present wall run_wall)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 2500000

variable {x : Row} {i j : Int}

def alarm (x : Row) (i : Int) (t : Nat) : Prop :=
  run x (t+11) i ≠ run x t (i-1) ∨ run x (t+11) (i-1) ≠ run x t (i-2)

theorem shift (x : Row) (i : Int) (s t : Nat) :
    alarm (run x s) i t ↔ alarm x i (s+t) := by
  simp only [alarm,←run_add,Nat.add_assoc]

theorem breach (h : Present x j false) : run x 11 (j-4) ≠ x (j-5) := by
  have west : Has x (j-15) 15 0x1859 := by
    have tab : ∀ r : Fin 15, (0x1859:Nat).testBit r.val = Steer.base (↑r.val-15) := by
      decide +kernel
    intro r hr
    rw [h.below _ (by omega),wall,show j-15+↑r-j=↑r-15 by omega]
    exact tab ⟨r,hr⟩
  have packet : Has x (j-15) 19 0x41859 := by
    apply west.append (m:=4) (b:=8)
    rw [show j-15+↑(15:Nat)=j by omega]
    exact h.window
  have bit := Steer.Cone.sound (t:=11) (m:=1) packet (by decide +kernel) 0 (by decide)
  rw [show j-15+↑(11:Nat)+↑(0:Nat)=j-4 by omega] at bit
  rw [←bit,h.below _ (by omega),wall,show j-5-j=(-5:Int) by omega]
  decide +kernel

theorem witness (h : Present x j false) (l : j≤i+3) :
    ∃ t≤(i+3-j).toNat, alarm x i t := by
  apply Classical.byContradiction
  intro no
  let n := (i+3-j).toNat
  have eq : run x 11 (i-1-↑n) = HiddenTile.Fir.view x (-1) (i-1-↑n) := by
    apply Center.recover
    intro t ht
    rw [←run_add,show 11+t=t+11 by omega,HiddenTile.Fir.view_run]
    simp only [HiddenTile.Fir.view,show -1+i=i-1 by omega,show -1+(i-1)=i-2 by omega]
    exact ⟨Classical.byContradiction fun e => no ⟨t,ht,.inl e⟩,
      Classical.byContradiction fun e => no ⟨t,ht,.inr e⟩⟩
  rw [HiddenTile.Fir.view,show i-1-↑n=j-4 by unfold n; omega,
    show -1+(j-4)=j-5 by omega] at eq
  exact breach h eq

theorem deadline (h : Present x j false) (k : Nat) (l : j-19*↑k≤i+3) :
    ∃ t, 65*k≤t ∧ t≤65*k+(i+3-j+19*↑k).toNat ∧ alarm x i t := by
  have mark : Present (run x (65*k)) (j-19*↑k) false := by
    rw [show j-19*↑k=j+Steer.move false*↑k by change j-19*↑k=j+(-19)*↑k; omega]
    exact h.repeat k
  obtain ⟨u,hu,a⟩ := witness mark l
  exact ⟨65*k+u,by omega,by omega,(shift x i _ _).mp a⟩

theorem recurring (h : Present x j false) (i : Int) (cut : Nat) :
    ∃ t≥cut, alarm x i t := by
  obtain ⟨t,lo,_,a⟩ := deadline (i:=i) h (cut/65+1+(j-i).toNat) (by omega)
  exact ⟨t,by omega,a⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Swing
