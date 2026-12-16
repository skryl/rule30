import Rule30.FlarePin

/-! The low branch enters an invariant shield at tick eight.
The high branch enters a westbound Flare wave at tick sixteen. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
set_option Elab.async false
variable {x y : Row} {a : Int} {b : Bool} {t u n m k : Nat}

def pos (n : Nat) := site n+6

theorem locked (g : Port x a) (h : x a=false) :
    Beam.Lock (run x 8) (a-7) 6 := by
  have d := follow g h (t:=8) (by decide)
  have z : ∀i : Fin 1024,(mask false 8).testBit i.val=true →
      (shield 6).testBit (i.val%512)=true := by decide +kernel
  rw [Beam.Lock,show a-7-2=a-9 by omega]
  refine ⟨d.1.phase (by decide),?_⟩
  have v := z ⟨_,short (run x 8) (a-9) 10⟩ d.2
  rwa [show wrd (run x 8) (a-9) 10%512=wrd (run x 8) (a-9) 9 from crop ..] at v

theorem opened (g : Port x (pos n)) (h : x (pos n)=true) :
    Wave (run x 16) (site n) 6 := by
  have d := follow g h (t:=16) (by decide)
  have z : ∀i : Fin 1024,(mask true 16).testBit i.val=true →
      (flight 6).testBit (i.val%32)=true := by decide +kernel
  rw [Wave,show center (site n) 6=pos n-9 by unfold center pos;omega]
  refine ⟨d.1.phase (by decide),?_⟩
  have v := z ⟨_,short (run x 16) (pos n-9) 10⟩ d.2
  rwa [show wrd (run x 16) (pos n-9) 10%32=wrd (run x 16) (pos n-9) 5 by
    let y := run x 16
    let a := pos n-9
    have h9 : wrd y a 10%512=wrd y a 9 := crop ..
    have h8 : wrd y a 9%256=wrd y a 8 := crop ..
    have h7 : wrd y a 8%128=wrd y a 7 := crop ..
    have h6 : wrd y a 7%64=wrd y a 6 := crop ..
    have h5 : wrd y a 6%32=wrd y a 5 := crop ..
    change wrd y a 10%32=wrd y a 5
    omega] at v

theorem prior (g : Port x (pos n)) (h : x (pos n)=b) (e : t≤delay b) :
    ¬lit (run x t) :=
  (follow g h e).1.quiet (by unfold pos site;omega) (by unfold pos site;omega)

theorem quiet (g : Port x (pos n)) (h : x (pos n)=false) : ¬rings x := by
  rintro ⟨t,f⟩
  by_cases e : t<8
  · exact prior g h (by simp [delay];omega) f
  have z := ((locked g h).keep (by decide) (t-8)).1
  rw [←run_add,show 8+(t-8)=t by omega] at z
  exact z.quiet (by unfold pos site;omega) (by unfold pos site;omega) f

theorem sent (g : Port x (pos n)) (h : x (pos n)=true) :
    first x (28+26*n) := by
  have z := ((opened g h).signal (by unfold flightTime;omega)).shift
    (fun j u => prior g h (by simp [delay];omega))
  rwa [show 16+(flightTime n-6)=28+26*n by unfold flightTime;omega] at z

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin
