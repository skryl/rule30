import Rule30.ForwardLoomBarrierApproach

/-! The lower inverse remains intact until the score comparison.
At its end only the bit at site 612 is needed. -/
namespace Rule30.ForwardLoom.Barrier
open HiddenTile Weave
open Scale (detector pin stop)
open Ruler (frame)

structure Locked (X : Nat → Row) (B : Int) (w : Script) (k : Nat) (s : Bool) : Prop where
  path : Safe X B
  load : Balance.Setup (X 0) w k
  input : X 0 (pin w)=s
  late : k≤score w s
  room : pin w+591≤B

namespace Locked
variable {X : Nat → Row} {B : Int} {s : Bool} {t : Nat} {w : Script} {k : Nat}

theorem span (a : Locked X B w k s) : 1756≤B := by
  have f := a.room
  rw [(Scale.layout w k).1] at f
  omega

theorem rim (a : Locked X B w k s) (l : t≤stop w k+612) (i : Nat) (u : i<2)
    (g : t=stop w k+612 → i=0) :
    moving X t (-↑(stop w k)+↑i)=frame (X 0) t (-↑(stop w k)+↑i) := by
  have h := Scale.bound _ _ _ a.late
  have b := a.room
  unfold pin at b
  rw [←Scale.geometry]
  exact a.path.bottom a.load.1 a.input (by omega) (by omega) i u (fun v => g (by omega))

theorem west (a : Locked X B w k s) (l : t≤stop w k+612) :
    ∀i< -↑(stop w k),moving X t i=frame (X 0) t i := by
  induction t with
  | zero => intro i _;simp [moving,frame,run]
  | succ t ih =>
    have e (i : Int) (h : i≤ -↑(stop w k)+1) :
        moving X t i=frame (X 0) t i := by
      by_cases f : i< -↑(stop w k)
      · exact ih (by omega) i f
      obtain ⟨v,r,g⟩ : ∃ v : Nat,i= -↑(stop w k)+↑v ∧ v<2 :=
        ⟨(i+↑(stop w k)).toNat,by omega,by omega⟩
      rw [r];exact a.rim (by omega) v g (by omega)
    intro i h
    have := a.span
    rw [a.path.cone _ _ _ (by omega),advance,advance,Ruler.origin,e _ (by omega),
      e _ (by omega),e _ (by omega)]

def closing (X : Nat → Row) (T : Nat) := X (T-23)

theorem shared (a : Locked X B w k s) (i : Int) (l : i≤612) :
    run (closing X (stop w k)) 635 i=run (X 0) (stop w k+612) i := by
  have := a.span
  have v : 23≤stop w k := by unfold stop;omega
  rw [closing,←a.path.window _ _ _ (by omega),show stop w k-23+635=stop w k+612 by omega]
  have f : moving X (stop w k+612) (i-↑(stop w k+612:Nat))=
      frame (X 0) (stop w k+612) (i-↑(stop w k+612:Nat)) := by
    by_cases e : i=612
    · rw [e,show (612:Int)-↑(stop w k+612:Nat)= -↑(stop w k)+↑(0:Nat) by omega]
      exact a.rim (by omega) _ (by decide) (fun _ => rfl)
    exact a.west (by omega) _ (by omega)
  rw [moving,frame,Int.sub_add_cancel] at f
  exact f

theorem wait (a : Locked X B w k s) : Balance.Wait (closing X (stop w k)) 23 := by
  intro d hd i hi
  have u : 23≤stop w k := by unfold stop;omega
  have := a.span
  have g := a.load.waiting a.input a.late d hd i hi
  let r := stop w k+612-(d+1)
  have v := a.rim (t:=r) (by unfold r;omega) i hi (by unfold r;omega)
  rw [←v,moving] at g
  rw [frame,closing,←a.path.window _ _ _ (by omega),
    show stop w k-23+(23+612-(d+1))=r by unfold r;omega,
    show -↑(23:Nat)+↑i+↑(23+612-(d+1):Nat)= -↑(stop w k)+↑i+↑r by unfold r;omega]
  exact g

end Locked
end Rule30.ForwardLoom.Barrier
