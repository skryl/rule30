import Rule30.CompassBellApertureSevenSoundPortRivetOctaveEdit

/-! A spare copy of each original input supplies the long
tape displays. These moving rays are separate from the live
instruction cells. They are never used by the alarm. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Octave
open Compass.Pulse (Word)

def spacing (m : Nat) := 2*decideAt m+4
def lane (m i : Nat) := origin m+↑(spacing m*i:Nat)
def bank (w : Word) : Row := fun i=>
  let m:=w.length
  let k:=(i-origin m).toNat
  if k%spacing m=0 then (true::w)[k/spacing m]?.getD false else false
def board (w : Word) := mount w (bank w)
def ink (x : Row) (m t : Nat) : Ink := (x (origin m+↑t+1),x (origin m+↑t))
def screen (x : Row) (m t : Nat) : Word := List.ofFn fun i : Fin m=>x (lane m (i.val+1)+↑t)
def Lane (x : Row) (b : Int) (r : Bool) (k : Nat) :=
  x b=r ∧ ∀i : Nat,1≤i → i≤2*k+1 → x (b+↑i)=false

variable {w : Word} {x : Row} {b : Int} {t k : Nat} {r : Bool}

theorem Lane.next (h : Lane x b r (k+1)) : Lane (Rule30.step x) (b+1) r k := by
  refine ⟨?_,fun i l u=>?_⟩
  · rw [Rule30.step,show b+1-1=b by omega,show b+1+1=b+↑(2:Nat) by omega,h.1,
      h.2 2 (by decide) (by omega),show b+1=b+↑(1:Nat) by omega,h.2 1 (by decide) (by omega)]
    cases r <;> rfl
  rw [Rule30.step,show b+1+↑i-1=b+↑i by omega,show b+1+↑i+1=b+↑(i+2:Nat) by omega,
    show b+1+↑i=b+↑(i+1:Nat) by omega,h.2 _ l (by omega),h.2 _ (by omega) (by omega),
    h.2 _ (by omega) (by omega)]
  rfl

theorem Lane.seen (h : Lane x b r k) (l : t≤k) :
    run x t (b+↑t)=r ∧ run x t (b+↑t+1)=false := by
  induction t generalizing x k b with
  | zero =>
    simp only [run,Int.natCast_zero,Int.add_zero]
    exact ⟨h.1,h.2 1 (by decide) (by omega)⟩
  | succ t ih =>
    obtain ⟨j,rfl⟩ : ∃j : Nat,k=j+1 := ⟨k-1,by omega⟩
    rw [show b+↑(t+1:Nat)=b+1+↑t by omega,show t+1=1+t by omega,run_add]
    exact ih h.next (by omega)

theorem free (w : Word) (i : Int) (l : origin w.length≤i) : board w i=bank w i := by
  apply Rail.start
  rw [(lengths w).2.1];exact l

theorem facts (w : Word) (i : Nat) :
    Lane (board w) (lane w.length i) ((true::w)[i]?.getD false) (decideAt w.length) := by
  have p : 0<spacing w.length := by unfold spacing;omega
  constructor
  · rw [free _ _ (by unfold lane;omega),bank,lane,
      show (origin w.length+↑(spacing w.length*i:Nat)-origin w.length).toNat=
        spacing w.length*i by omega]
    simp [Nat.mul_div_cancel_left _ p]
  intro j l r
  have u : j<spacing w.length := by unfold spacing;omega
  rw [free _ _ (by unfold lane;omega),bank,lane,
    show (origin w.length+↑(spacing w.length*i:Nat)+↑j-origin w.length).toNat=
      spacing w.length*i+j by omega]
  simp [Nat.mul_add_mod,Nat.mod_eq_of_lt u,show j≠0 by omega]

theorem initial (w : Word) : bank w (origin w.length)=true := by simp [bank]

theorem constants (w : Word) (l : t≤decideAt w.length) :
    ink (run (board w) t) w.length t=bits := by
  have a := (facts w 0).seen l
  simp [lane] at a
  exact Prod.ext a.2 a.1

theorem shown (w : Word) (l : t≤decideAt w.length) :
    screen (run (board w) t) w.length t=w := by
  unfold screen
  apply List.ext_getElem (by simp)
  intro i a b
  rw [List.getElem_ofFn]
  simpa [List.getElem?_eq_getElem b] using ((facts w (i+1)).seen l).1

end Octave

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
