import Rule30.TrackChimeRoute

/-! The Walker dates are on the block lattice already. A finite delay
of at most 34 blocks aligns every input to the same receiver, with
arbitrarily many extra full cycles if needed. The supply assumption is
about actual Rule 30 cells. No existence of such a source is asserted. -/
namespace Rule30.TrackChime.Beat
open TagRelay.Apex.Beacon.Long (test count)
open DoubleRelay.Bobbin.Track DoubleRelay.Bobbin ForwardLoom.Spur
open Rotor.Front.Pair.Compass.Queue (code panel)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1400000

def pause (v : Word) (k : Nat) := 4194304*((4*delay v)%35+35*k)
def shift (v : Word) (k t : Nat) := t+(pause v k-delay v)

theorem aligned (v : Word) (k : Nat) :
    delay v≤pause v k ∧ pause v k%35=delay v ∧ pause v k%4194304=0 := by
  have := boundedDelay v
  unfold pause
  omega

theorem bounded (v : Word) : pause v 0≤4194304*34 := by unfold pause;omega

theorem grid (P : Word) (a : 0<P.length) :
    (panel (TrackChime.table P)).P%4194304=0 := by
  rw [ticks P a,show 192*P.length+92=22+(192*P.length+70) by omega,Nat.pow_add,
    show 2^22=4194304 from rfl]
  omega

theorem support {p : CTS.Program} (m : (panel p).P%4194304=0)
    (v : Word) (k : Nat) {t : Nat} (e : events p v (pause v k) t) :
    ∃n,date 0 n=t := by
  obtain ⟨i,_,rfl⟩ := e
  unfold Walker.time
  have h (a : Nat) : (panel p).P*a%4194304=0 := by rw [Nat.mul_mod,m,Nat.zero_mul]
  have g (a : Nat) : ∃n,date 0 n=pause v k+(panel p).P*a := by
    refine ⟨(pause v k+(panel p).P*a)/4194304,?_⟩
    have := h a
    have := (aligned v k).2.2
    unfold date
    omega
  exact g _

theorem delayed {p : CTS.Program} (m : (panel p).P%4194304=0)
    (v : Word) (k : Nat) {u : Nat → Bool}
    (h : ∀n,u n=true ↔ events p v (pause v k) (date 0 n)) :
    Routed (events p v (delay v)) (trace u 0) (shift v k) := by
  have a := aligned v k
  constructor
  · intro i j _ _ l
    unfold shift
    omega
  · intro i _
    unfold shift
    omega
  intro t
  have z : trace u 0 t ↔ events p v (pause v k) t := by
    constructor
    · rintro ⟨n,g,rfl⟩
      exact (h n).mp g
    intro g
    obtain ⟨n,rfl⟩ := support m v k g
    exact ⟨n,(h n).mpr g,rfl⟩
  rw [z]
  constructor
  · rintro ⟨i,e,rfl⟩
    exact ⟨_,⟨i,e,rfl⟩,by unfold shift;omega⟩
  rintro ⟨_,⟨i,e,rfl⟩,rfl⟩
  exact ⟨i,e,by unfold shift;omega⟩

variable {n : Nat} (program : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

/-- One sufficient hardware contract. On each request present the
corresponding block value, low in the absence of a Walker high. -/
def supplies (x : Row) (k : Nat) :=
  ∀i j,j<4 → Gate.asked x (4*i+j) → (bit x (4*i+j)=true ↔
    wire program s (pause (Fixed.input program s) k) (date 0 i))

theorem supplied {x : Row} {k : Nat} (g : Armed x 0) (b : supplies program s x k) :
    ∃u,agrees x 0 u ∧ Routed (source program s) (trace u 0) (shift (Fixed.input program s) k) := by
  classical
  let u (i : Nat) := decide (wire program s (pause (Fixed.input program s) k) (date 0 i))
  have h : repeated x u := by
    intro i j l r
    exact Bool.eq_iff_iff.mpr ((b i j l r).trans (decide_eq_true_iff.symm))
  exact ⟨u,enough g h,delayed (p:=Fixed.source) (grid Fixed.P (List.length_pos_iff.mpr Fixed.nonempty))
    _ _ (fun _ => decide_eq_true_iff)⟩

theorem alarmOfSupply {x : Row} {k : Nat} (g : Armed x 0) (b : supplies program s x k)
    (dense : Bool) :
    (∃t,test count dense x t) ↔ Halts (Two.step program) (Two.stopped program) s := by
  obtain ⟨_,l,h⟩ := supplied program s g b
  exact conditional program s g l h dense

theorem repeatedAlarm {x : Row} {k : Nat} (g : Armed x 0) (b : supplies program s x k)
    (dense : Bool) :
    (∃j,∀m,j≤m → test count dense x (1048576*m+15163)) ↔
    Halts (Two.step program) (Two.stopped program) s := by
  obtain ⟨_,l,h⟩ := supplied program s g b
  exact persistent program s g l h dense

end Rule30.TrackChime.Beat
