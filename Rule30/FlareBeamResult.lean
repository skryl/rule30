import Rule30.FlareBeamRead

/-! Any contact far enough from the alarm already decides whether it will ring. Later changes strictly east of the aperture cannot change the decision. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {t u n m i j k r : Nat} {a : Int} {b : Bool}

variable {p : Nat} {e : Check}

theorem before (w : Base x a (p:Int)) (l : 395≤a) (s : ((p:Int)-a)%13=12) (g : t≤382) :
    waiting x t := by
  intro j f
  have u : Base (run x j) (a-↑j) (p+38*↑j) := by
    have z := (cone w (rfl : wrd x a 400=wrd x a 400) j).1
    exact z
  exact u.quiet (by omega) (by omega)

theorem lock (v : Valid p b e) (f : e.pulse=false)
    (w : Base x a (p:Int)) (h : Quiet.Beam x 0 a b r) (z : 386≤r)
    (l : 395≤a) (s : ((p:Int)-a)%13=12) : ¬rings x := by
  have c := checked v w h z
  obtain ⟨k,_,g,_,d,_,q,_⟩ := v
  simp only [Check.phaseAt,Check.length,Check.mask,Check.anchor,f,if_false,
    Bool.false_eq_true] at d c q
  have m : Lock (run x e.ticks) (e.centerAt a+2) e.age := by
    rwa [Lock,Int.add_sub_cancel]
  rintro ⟨j,u⟩
  by_cases t : j<e.ticks
  · exact before w l s k j t u
  have y := (m.keep d (j-e.ticks)).1
  rw [←run_add,show e.ticks+(j-e.ticks)=j by omega] at y
  exact y.quiet (by unfold Check.centerAt;omega) (by unfold Check.centerAt;omega) u

def Check.endAt (e : Check) (a : Int) :=
  (↑e.ticks+2*e.centerAt a-↑(e.age%2):Int).toNat

theorem trigger (v : Valid p b e) (f : e.pulse=true)
    (w : Base x a (p:Int)) (h : Quiet.Beam x 0 a b r) (z : 386≤r)
    (l : 395≤a) (s : ((p:Int)-a)%13=12) : first x (e.endAt a) := by
  have c := checked v w h z
  obtain ⟨k,_,g,_,d,_,q,_⟩ := v
  simp only [Check.phaseAt,Check.length,Check.mask,Check.anchor,f,if_true] at d c q
  let n := ((e.centerAt a+↑(e.age/2)-9)/13).toNat
  have J : Flare.site n=e.centerAt a+↑(e.age/2) := by
    unfold n Check.centerAt Flare.site
    unfold phase at q
    omega
  have m : Wave (run x e.ticks) (Flare.site n) e.age := by
    rw [Wave,center,J,Int.add_sub_cancel,Nat.mod_eq_of_lt d]
    exact c
  have p := (m.signal (by unfold flightTime;unfold Flare.site Check.centerAt at J;omega)).shift
    (before w l s k)
  rwa [show e.endAt a=e.ticks+(flightTime n-e.age) by
    unfold Check.endAt flightTime;unfold Flare.site at J
    unfold Check.centerAt at *
    omega]

theorem verdict (p : Fin 143) (w : Base x a p.val) (h : Quiet.Beam x 0 a b r)
    (z : 386≤r) (l : 395≤a) (s : ((p.val:Int)-a)%13=12) :
    rings x ↔ send p.val b=true := by
  have v := tested p b
  rw [←v.2.2.2.2.2.1]
  cases u : (entry p.val b).pulse
  · exact iff_of_false (lock v u w h z l s) (by decide)
  exact iff_of_true (trigger v u w h z l s).rings rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beam
