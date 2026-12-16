import Rule30.WatchHeadCanalEncoreSource

import Rule30.WatchHeadCanalEncoreRun

/-! The first rule, generated mark and initial reproduction all have
standard moves on one two-entry Binary clock. The compact Siren suffix
uses the same physical row at tick 18 and the same four header bits.
Its doubled stride counts the already consumed first command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
open Watched.Control.Seven.Edge (Sound.Quiet)
open Fast (Top Clock)
open Watched.Control.Motion.Vault (Ray.walk)
open Flare.Focus.Path (state live)

variable (m a : Bool)

theorem upper : Top (place 0 m a) (root 0) (bits m a) := bed.exposed 0 _

private theorem returns : Ray.walk (bits m a) 2 >>> 37=bits m a >>> 37 := by
  cases m <;> cases a <;> decide +kernel

def sender : Clock where
  x := place 0 m a
  d := root 0+37
  P := 2
  E := Binary.age 0 [a]
  B := fun j => witness (site 0) (root 0+37) (2^(1+j))
  H := (upper m a).returns (k:=37) (returns m a)
  L := by
    intro j
    have h := (bed.bottom 0 (bits m a)).changed (root 0+37) (1+j)
    rw [Nat.pow_add] at h ⊢
    exact h

theorem loaded : Binary.Loaded (sender m a) program := by
  have g : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (bits m a).testBit (37+i.val))=Fast.raw program := by
    cases m <;> cases a <;> decide +kernel
  apply Eq.trans _ g
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  rw [←upper m a]
  change place 0 m a (root 0+37+↑i.val)=_
  apply congrArg (place 0 m a);omega

theorem report :
    Binary.Report (sender m a) [1,4] 1 1 0 ↔ a=true := by
  have g := Binary.markedStep (sender m a) (p:=goal) (loaded m a)
    (Binary.start _ (p:=program) (w:=[a]) rfl) 1
  apply g.symm.trans
  cases a
  · exact iff_of_false (fun h => Option.noConfusion h.2) (by decide)
  exact iff_of_true ⟨rfl,rfl⟩ rfl

def phaseBase := root 0+18
def phaseBits := Ray.walk (bits m true) 18
def nextRow := run (place 0 m true) 18

theorem fresh : Top (nextRow m) phaseBase (phaseBits m) :=
  Fork.advance (upper m true) 18

private theorem border : Lower (nextRow m) (-328) 0 := by
  have q : Watched.Control.Seven.Edge.Sound.Quiet (place 0 m true) 18 :=
    fun i h => (first 0 m).2 i (by unfold stamp;omega)
  have h := q.lower (bed.bottom 0 _)
  exact (Fork.westward h 8).phase (by decide)

private theorem renewed : Ray.walk (phaseBits m) 4 >>> 38=phaseBits m >>> 38 := by
  cases m <;> decide +kernel

def suffix : Clock where
  x := nextRow m
  d := phaseBase+38
  P := 4
  E := Binary.age 0 [true]
  B := fun j => witness (-328) (phaseBase+38) (2^(2+j))
  H := (fresh m).returns (k:=38) (renewed m)
  L := by
    intro j
    have h := (border m).changed (phaseBase+38) (2+j)
    rw [Nat.pow_add] at h ⊢
    exact h

theorem shared : Binary.Loaded (suffix m) Refrain.program := by
  have g : (List.ofFn fun i : Fin (Fast.raw Refrain.program).length =>
      (phaseBits m).testBit (38+i.val))=Fast.raw Refrain.program := by
    cases m <;> decide +kernel
  apply Eq.trans _ g
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  rw [←fresh m]
  change nextRow m (phaseBase+38+↑i.val)=_
  apply congrArg (nextRow m);omega

theorem sameOrbit (i : Int) (k : Nat) :
    (suffix m).row k (i+18)=run (place 0 m true) (18+4*k) (i+↑(18+4*k:Nat)) := by
  change run (run (place 0 m true) 18) (4*k) (i+18+↑(4*k:Nat))=_
  rw [←run_add]
  congr 1;omega

theorem command (k : Nat) :
    let c := suffix m
    let i := Binary.elapsed Refrain.program [true] k
    let j := Binary.elapsed Refrain.program [true] (k+1)
    let s := Refrain.current true k
    Binary.State c s i ∧ Binary.parse c 4 (c.row i) k s.tape=true ∧
    i<j ∧ (∀d,Binary.Move c [4] (c.row i) d ↔ i+d=j) ∧
    Binary.State c (Refrain.current true (k+1)) j := by
  obtain ⟨p,q,t,u,g,h,v⟩ := Binary.move (shared m) rfl (Refrain.active (k+1))
  dsimp only
  unfold Refrain.current
  rw [Flare.Focus.Path.successor,←h]
  refine ⟨p,q,by omega,?_,v⟩
  intro d
  exact (g d).trans Nat.add_left_cancel_iff.symm

theorem train (k : Nat) :
    let c := suffix m
    let i := Binary.elapsed Refrain.program [true] (1+4*k)
    Binary.parse c 4 (c.row i) (1+4*k) (List.replicate (k+1) Siren.flag).flatten=true := by
  have h := (command m (1+4*k)).2.1
  rw [(Refrain.aligned k).1,Refrain.ready,Siren.rawTrain] at h
  exact h

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Encore
