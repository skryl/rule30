import Rule30.TrackFlagSoloClose

/-! The opening marker is equivalent to the selected tape bit.
Recovering the alignment is needed to exclude partial reception of
a correctly matched square. -/
namespace Rule30.TrackPairRead.Solo
open Rotor.Front.Pair.Compass
open Ruler (frame)
open Pulse (Word)
open TrackFlag.Walk.Feed (date valid wins)
open Single (Begins)
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {p : CTS.Program} {e : Nat} {w : Word}

theorem inverse (a b c d e f : Bool) :
    let u := localRule a b c
    let v := localRule b c d
    let w := localRule c d e
    a=false → localRule false u v=true → localRule v w f=true → u=true := by
  decide +revert

theorem recovered (a : Begins p) (g : valid p e) (h : wins w e)
    (v : Single.mark (view p ((Queue.code p).row w)) (date p e-2)) :
    tape p w e (ray e)=true := by
  let r := ray e
  have y := room p e
  have l : date p e≤finish p e := Nat.le_add_right ..
  have i := v.2.1
  have j := v.2.2.1
  rw [show date p e-2-2=date p e-4 by omega,atRay (before ..)] at i
  rw [show date p e-2-1=date p e-3 by omega,atRay (through g (by omega) (by omega))] at j
  change tape p w e (r-1)=false at j
  have q := previous a g h (r-1) (by omega) (by unfold r ray;omega)
  have k := previous a g h (r+1) (by omega) (by unfold r ray;omega)
  rw [j,Int.sub_add_cancel,show r-1+2=r+1 by omega] at q
  rw [show r+1+1=r+2 by omega,show r+1+2=r+3 by omega] at k
  let b (i : Int) := frame ((Queue.code p).row w) (date p e-4) i
  have update (x : Int) : tape p w e x=localRule (b x) (b (x+1)) (b (x+2)) := by
    unfold b tape
    rw [show date p e-3=date p e-4+1 by omega,TrackFlag.Walk.update]
  rw [update,update,show r+1+1=r+2 by omega,show r+1+2=r+3 by omega] at q
  rw [update,update (r+2),show r+1+1=r+2 by omega,show r+1+2=r+3 by omega,
    show r+2+1=r+3 by omega] at k
  rw [update]
  exact inverse (b r) (b (r+1)) (b (r+2)) (b (r+3)) (b (r+2+2)) _ i q k

theorem forward (a : Begins p) (g : valid p e) (h : wins w e) (i : Int)
    (l : ray e-1≤i) (u : i+2<0) (v : tape p w e i=true) : tape p w e (i+3)=true := by
  have r := previous a g h i l (by omega)
  have s := previous a g h (i+1) (by omega) (by omega)
  rw [v] at r
  have j : tape p w e (i+1)=false ∧ tape p w e (i+2)=false := by
    simpa [localRule] using r
  rw [j.1,show i+1+1=i+2 by omega,j.2,show i+1+2=i+3 by omega] at s
  simpa [localRule] using s

theorem reverseAlign (a : Begins p) (g : valid p e) (h : wins w e)
    (v : tape p w e (ray e)=true) : tape p w e (-8-↑(phase e))=true := by
  have go (n : Nat) (l : ray e+3*↑n<0) : tape p w e (ray e+3*↑n)=true := by
    induction n with
    | zero => simpa using v
    | succ n ih =>
      rw [show ray e+3*↑(n+1:Nat)=ray e+3*↑n+3 by omega]
      exact forward a g h _ (by omega) (by omega) (ih (by omega))
  have f : ray e+3*↑(4*e+2+phase e:Nat)= -8-↑(phase e) := by unfold ray depth span;omega
  rw [←f]
  exact go _ (by omega)

def good (p : CTS.Program) (w : Word) (e : Nat) :=
  valid p e ∧ wins w e ∧ tape p w e (-8-↑(phase e))=true

theorem detected (a : Begins p) (w : Word) (t : Nat) :
    Single.Reader.hit (view p ((Queue.code p).row w)) t=true ↔
    ∃e,good p w e ∧ t=finish p e+3 := by
  rw [Single.Reader.atTick]
  constructor
  · rintro ⟨l,h⟩
    obtain ⟨d,g,z,b,u⟩ := exact a h
    exact ⟨d,⟨g,z,reverseAlign a g z (recovered a g z b)⟩,by omega⟩
  rintro ⟨d,⟨g,z,b⟩,rfl⟩
  exact accepts a g z (aligned a g z b)

end Rule30.TrackPairRead.Solo
