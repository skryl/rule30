import Rule30.TrackQuorumSubsetStream
import Rule30.TrackQuorumDenseGuard
import Rule30.TrackBeaconExtent

/-! Once the last symbol can be identified, the state is already
an exact representative for all future samples and never changes
again. The bound need not be known by the receiver. -/
namespace Rule30.TrackQuorum.Subset
open DoubleRelay.Bobbin
open Track (Fixed.source Fixed.encoding)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

def tape (a : Key) := Track.Fixed.tape (amount a)
def stop (a : Key) := Dense.stamp Track.Fixed.source (tape a).length+1

theorem different {t : Nat} {w : Word} (l : Dense.stamp Track.Fixed.source w.length<t)
    (h : DFA.Agree t blank (Dense.transcript Track.Fixed.source w)) : False := by
  let M := Two.CM.example3
  let x := w.length+1
  let v := Half.tape M x t
  have large : w.length<v.length :=
    TrackBeacon.Extent.fixed (Two.CM.program M) (Two.CM.start M ⟨0,x,t⟩)
  have r := TrackLyric.Half.large M x t
  have c : Dense.through Track.Fixed.source w v (Dense.stamp Track.Fixed.source w.length) := by
    intro i b
    have a := DFA.room t
    exact (h _ (by omega : i<t)).symm.trans
      (DFA.agrees M x t t (by omega) i 0 (by omega)).symm
  exact Nat.ne_of_lt large (congrArg List.length (Dense.enough (Nat.le_refl _) c))

variable {t : Nat} {k : Key} {a : State}

theorem resolved (h : Valid k t a) (l : stop k≤t) :
    ∃b,a=some b ∧ tape b=tape k := by
  have g : Dense.stamp Track.Fixed.source (tape k).length<t := l
  cases a with
  | none => exact False.elim (different g h.prior)
  | some b =>
    refine ⟨b,rfl,Eq.symm (Dense.enough (p:=Track.Fixed.source) (Nat.le_refl _) ?_)⟩
    intro i c
    exact (h.prior i (by omega)).symm

theorem fixed (p : Two.CM.Table) (x y : Nat) :
    let k := key p x y
    let t := stop k
    ∃b,tape b=tape k ∧ ∀i,t≤i → register (signal k) i=some b := by
  let u := key p x y
  obtain ⟨b,e,q⟩ := resolved (invariant p x y (stop u)) (Nat.le_refl _)
  have same : signal b=signal u :=
    congrArg (fun w => DFA.column (Track.Fixed.encoding.row w)) q
  refine ⟨b,q,fun i l => ?_⟩
  change stop u≤i at l
  change register (signal u) i=some b
  induction l with
  | refl => exact e
  | step _ ih => rw [register,ih,update,read,same,if_pos rfl]

theorem held (p : Two.CM.Table) (x y : Nat) (t : Nat) :
    let k := key p x y
    let a := register (signal k) t
    let u := min (size k) (radius (min t (stop k)))
    a ∈ pool u := by
  let k := key p x y
  dsimp only
  by_cases l : t≤stop k
  · rw [Nat.min_eq_left l]
    exact limited p x y t
  have r : stop k≤t := by omega
  obtain ⟨b,_,f⟩ := fixed p x y
  rw [Nat.min_eq_right r,f t r,←f (stop k) (Nat.le_refl _)]
  exact limited p x y (stop k)

end Rule30.TrackQuorum.Subset
