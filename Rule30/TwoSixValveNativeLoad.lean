import Rule30.TwoSixValveNativeOrbit

/-!
The residue of any successful load is forced by its first ten
tap readings. This recovers the entire short suffix at that time.
-/
namespace Rule30.Two.Six.Valve.Native
open Ray.Field (Board Calibrated)
open Transit.Front (sample find)
open Arithmetic (Agree Tape)
open Ruler (frame)

variable {s : Board} {d : Digit} {w : List Bool} {t : Nat}

theorem phase (h : Calibrated s) (z : Shows s.row (start (d.val.testBit 0)))
    (v : ∀ j (l : j<10), (s.after t).read j=(key d)[j]'(by rw [key_length];exact l)) :
    t%2^10=date d := by
  let f : Tape := fun j => (key d)[j]?.getD false
  have ref : Agree 10 (sample s.row 1 s.tap 0 0 (date d)) f := by
    intro j l
    have e := z.after (date d)
    rw [(used d).2] at e
    simp only [sample,Nat.zero_add,Nat.pow_zero,Nat.one_mul,f,
      List.getElem?_eq_getElem (show j<(key d).length by rw [key_length];exact l),
      Option.getD_some,taps h z ⟨j,l⟩]
    exact (e _).symm.trans (observed d ⟨j,l⟩)
  have actual : Agree 10 (sample s.row 1 s.tap 0 0 (t%2^10)) f := by
    intro j l
    have g := h.rays.periodic 0 0 (t%2^10) 10 (t/2^10) j l
    rw [Nat.mod_add_div] at g
    rw [←g]
    simp only [sample,Nat.zero_add,Nat.pow_zero,Nat.one_mul,f,
      List.getElem?_eq_getElem (show j<(key d).length by rw [key_length];exact l),
      Option.getD_some]
    have m := v j l
    rw [Board.read,h.stable] at m
    exact m
  exact (h.rays.unique (Nat.mod_lt _ (Nat.two_pow_pos _)) actual).symm.trans
    (h.rays.unique (used d).1 ref)

theorem launch (h : Calibrated s) (z : Shows s.row (start (d.val.testBit 0)))
    (v : ∀ j (l : j<10), (s.after t).read j=(key d)[j]'(by rw [key_length];exact l)) :
    Shows (frame s.row t) (word d) := by
  have r := cycles z t
  rw [phase h z v,(used d).2] at r
  exact r

theorem pre_key (d : Digit) : pre (d.val.testBit 0)<+:key d := ⟨_,rfl⟩

theorem prime {a : Log.Entry 0} {u : Track.Machine 0} (p : key d<+:w)
    (e : Track.Prime (Loader.seed w) w a u) :
    Shows (frame (Loader.seed w).row u.port.now) (word d) := by
  have b := seeded ((pre_key d).trans p)
  have h := Loader.calibrated w
  obtain ⟨_,_,r,_⟩ := e.loaded h
  apply launch h b
  intro j l
  obtain ⟨y,rfl⟩ := p
  rw [r _ (by rw [List.length_append,key_length];omega),List.getElem_append_left
    (by rw [key_length];exact l)]

end Rule30.Two.Six.Valve.Native
