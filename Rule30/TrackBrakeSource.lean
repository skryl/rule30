import Rule30.TrackBrakeCollect

/-! All complete rounds through the first odd input length, for a
literal family of the eight-rule cyclic program. The circuit evaluates
whole generations in parallel. Its dates differ from the source times. -/
namespace Rule30.TrackBrake
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open TrackKiln (source)
set_option Elab.async false

theorem thin_at (w : Word) (k i : Nat) : (thin w k)[i]?=w[2^k*i]? := by
  induction k generalizing w with
  | zero => simp [thin]
  | succ k ih => rw [thin,ih,Track.thin_at,Nat.pow_succ',Nat.mul_assoc]

theorem next (w : Word) (k : Nat) : thin w (k+1)=Track.thin (thin w k) := by
  apply List.ext_getElem?
  intro i
  rw [thin_at,Track.thin_at,thin_at,Nat.pow_succ,Nat.mul_assoc]

variable {d m k : Nat} {w : Word}

theorem down (P : Word) (l : w.length=2^d*m) (h : k≤d) :
    (Track.machine P).state (false,w) k=(false,thin w k) := by
  have g : w.length=2^k*(2^(d-k)*m) := by
    rwa [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le h]
  obtain ⟨u,e,_,a⟩ := Track.down P w k _ g
  have c : u=thin w k := List.ext_getElem? (fun i => by rw [a,thin_at])
  rwa [c] at e

theorem canonical (P w : Word) : source P w=Weave.start (Track.machine P).compile (false,w) := rfl

theorem reaches (P : Word) (l : w.length=2^d*m) (h : k≤d) :
    Code.epoch (source P w) (2*k)=Weave.start (Track.machine P).compile (false,thin w k) := by
  rw [canonical,Weave.at_round,Weave.Machine.simulated,down P l h]

theorem stage (P : Word) (l : w.length=2^d*m) (h : k≤d) :
    let x := load d w
    let read := snapshot x d w.length
    read (clock (2*k))=(Code.epoch (source P w) (2*k)).tape ∧
    read (clock (2*k+1))=(Code.epoch (source P w) (2*k+1)).tape ∧
    read (clock (2*k+2))=(Code.epoch (source P w) (2*k+2)).tape := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [even _ _ _ (by omega),reaches P l h];rfl
  · rw [odd _ _ _ h,Code.epoch,reaches P l h,Weave.first]
    exact (TrackKiln.middle P (thin w k)).symm
  rw [show 2*k+2=2*(k+1) by omega,even _ _ _ (by omega),canonical,
    Weave.at_round,Weave.Machine.simulated,Weave.Machine.state,down P l h,Track.halve,next]
  rfl

theorem generations (P : Word) (l : w.length=2^d*m) :
    inlet (load d w) d w.length=(source P w).tape ∧
    ∀ j,j≤2*d+2 →
      snapshot (load d w) d w.length (clock j)=(Code.epoch (source P w) j).tape := by
  refine ⟨entry _ _,?_⟩
  intro j t
  by_cases e : j=2*d+2
  · rw [e];exact (stage P l (Nat.le_refl _)).2.2
  have q := stage (k:=j/2) P l (by omega)
  rcases show j=2*(j/2) ∨ j=2*(j/2)+1 by omega with r|r
  · exact r.symm ▸ q.1
  exact r.symm ▸ q.2.1

/-- The input and generated carriers in the two sweeps correspond to
actual high commands of the source, including phases 6 and 7 which
erase the odd-indexed records. -/
theorem commands (P : Word) (l : w.length=2^d*m) (h : k≤d)
    (j : Nat) (a : Bool) (e : w[2^k*j]?=some a) :
    let t := Weave.clock (Track.machine P).compile (false,w) k
    let x := source P w
    let z := place d (2^k*j) (2+a.toNat)
    Track.Fires x a.toNat (t+(8*j+a.toNat)) ∧
    Track.Fires x (4*(j%2)+2+a.toNat) (t+(8*(thin w k).length+(12*j+2+a.toNat))) ∧
    watch (load d w) z (clock (2*k))=(true,true,false) ∧
    watch (load d w) z (clock (2*k+1))=(true,false,true) := by
  dsimp only
  have e' : (thin w k)[j]?=some a := by rw [thin_at,e]
  have c := Weave.Machine.reached (Track.machine P) (false,w) k
  rw [down P l h] at c
  have g := Track.Shape.first_fires P false e'
  rw [show 4*false.toNat+a.toNat=a.toNat by simp] at g
  have u : k≤depth (d+1) (2^k*j) := (layer _ _ _ (by omega)).mpr ⟨j,rfl⟩
  have v := intervention (d:=d) (k:=2*k) e (by omega) (by omega)
  rw [show phase (2*k)=false by simp [phase],show phase (2*k+1)=true by simp [phase]] at v
  exact ⟨g.shift c,(Track.Shape.second_fires P e').shift c,v.1,v.2.1⟩

end Rule30.TrackBrake
