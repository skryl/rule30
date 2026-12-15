import Rule30.DoubleTapeBeaconCounter

/-! A variable upper observation can affect the command while the
entire next lower program stays independent. It suffices to certify
two rays at each tick before the last, with no restriction on any
unknown upper cells. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Sensor
open Ruler Routing.Op Two.Feedback.Five
set_option Elab.async false

variable {x y : Row} {t w b v n : Nat}

private theorem below {j : Int} (l : ∀ i<j, x i=y i)
    (edge : ∀ u<t, ∀ i<2, frame x u (j+(i:Nat))=frame y u (j+i)) :
    ∀ i<j, frame x t i=frame y t i := by
  induction t with
  | zero => rwa [Ruler.origin,Ruler.origin]
  | succ t ih =>
    have eq (i : Int) (hi : i≤j+1) : frame x t i=frame y t i := by
      by_cases a : i<j
      · exact ih (fun u hu => edge u (by omega)) _ a
      have e := edge t (by omega) (i-j).toNat (by omega)
      rwa [show j+↑(i-j).toNat=i by omega] at e
    intro i hi
    rw [Ruler.add,Ruler.add,tick,tick,eq _ (by omega),eq _ (by omega),eq _ (by omega)]

def Test (b n v t : Nat) :=
  ∀ u : Fin t, 2≤Quick.clear b n u.val ∧
    ∀ i : Fin 2, (evolve b u.val).testBit i.val=(evolve v u.val).testBit i.val

theorem shield (a : LeftEq x (Loop.load v t w y)) (f : Fits x (-↑w) n b)
    (s : Test b n v t) :
    LeftEq (Guarded.after x t w) y := by
  let z := Loop.load v t w y
  have full : Fits z (-↑w) (2*t) v := by
    have p := (Loop.load.full (y:=y) (v:=v) (t:=t) (x:=Loop.load v t (2*t) y)
      (fun _ _ => rfl)).1
    intro i hi
    have h := p i hi
    unfold z
    rw [Loop.load,shift]
    rw [Loop.load,shift] at h
    rwa [show -↑w+↑i+(↑w-2*↑t)= -↑(2*t:Nat)+↑i+(↑(2*t:Nat)-2*↑t) by omega]
  have endTape := Loop.load.endTape (show LeftEq z (Loop.load v t w y) from fun _ _ => rfl) full
  have eq : ∀ i< -↑w, frame x t i=frame z t i := by
    apply below (fun i hi => a i (by omega))
    intro u lt i hi
    obtain ⟨lo,d⟩ := s ⟨u,lt⟩
    change 2≤Quick.clear b n u at lo
    rw [Quick.reveal f u i (by omega),read full _ _ (by omega)]
    exact d ⟨i,hi⟩
  intro i hi
  exact (eq (i+ -(w:Int)) (by omega)).trans (endTape i hi)

theorem input (a : LeftEq x (Loop.load v t w y)) (le : w≤2*t)
    (small : b<2^w) (eq : ∀ i<w, v.testBit i=b.testBit i)
    {r : Nat} (f : Fits x 0 n r) :
    Fits x (-↑w) (w+n) (b ||| r <<< w) := by
  have h : Fits x (-↑w) w b := fun i hi => (Loop.load.start a le i hi).trans (eq i hi)
  exact h.join (by rw [show -(w:Int)+w=0 by omega];exact f) small

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Sensor
