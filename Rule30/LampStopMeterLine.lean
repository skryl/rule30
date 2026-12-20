import Rule30.LampStopMeterWire

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
set_option Elab.async false
set_option maxHeartbeats 10000000

/-!
Literal independent cells on the right half-line. An eight-tick word
at absolute site zero occurs at some time iff at least one cell is set.
A finite list (zero continued) gives a finite patch of the same periodic
material on both exteriors. A general stream is a mathematical input,
not a way to encode the future of a computation into an initial row.
-/

namespace Field.Machine.Finite.Beacon

def pin (m : Nat) : Int := 20*↑m+8

def wire (f : Bits) : Row := fun j =>
  wallpaper j ^^ (decide (j.toNat%20=8) && f (j.toNat/20))

def Asked (f : Bits) (m : Nat) := f m=true ∧ ∀k<m, f k=false

theorem literal (f : Bits) (m : Nat) : wire f (pin m)=f m := by
  rw [wire,pin,wallpaper,show (-((20:Int)*↑m+8)%20).toNat=12 by omega,
    show ((20:Int)*↑m+8).toNat%20=8 by omega,
    show ((20:Int)*↑m+8).toNat/20=m by omega]
  cases f m <;> rfl

theorem outside (f : Bits) (j : Int) (l : ∀m,j≠pin m) : wire f j=wallpaper j := by
  have a := l (j.toNat/20)
  unfold pin at a
  simp [wire,show j.toNat%20≠8 by omega]

theorem finite (f : Bits) (N : Nat) (h : ∀m,N≤m → f m=false) (j : Int)
    (a : j<8 ∨ pin N≤j) : wire f j=wallpaper j := by
  rw [wire]
  unfold pin at a
  by_cases e : j.toNat%20=8
  · rw [h _ (by omega)]
    simp
  · simp [e]

variable {f : Bits} {m : Nat}

theorem exposed (h : Asked f m) : Launch (wire f) m := by
  refine ⟨?_,?_⟩
  · intro j l
    rw [wire]
    by_cases e : j.toNat%20=8
    · rw [h.2 _ (by omega)]
      simp
    · simp [e]
  · intro r
    have eq (i : Fin 20) :
        (picture (i.val%20) 0 ^^ decide (i.val=12))=(0xf9ba8:Nat).testBit i := by
      decide +revert +kernel
    rw [wire,wallpaper,←eq r,
      show (-((20:Int)*↑m+20-↑r.val)%20).toNat=r.val%20 by omega]
    by_cases e : r.val=12
    · rw [show ((20:Int)*↑m+20-↑r.val).toNat/20=m by omega,
        h.1,show ((20:Int)*↑m+20-↑r.val).toNat%20=8 by omega]
      simp [e]
    · rw [decide_eq_false (show ((20:Int)*↑m+20-↑r.val).toNat%20≠8 by omega)]
      simp [e]

theorem first (h : Asked f m) : First (wire f) (5+30*m) false := triggered (exposed h)

theorem idle (h : ∀k,f k=false) : wire f=wallpaper := by
  funext j
  simp [wire,h]

theorem rings (f : Bits) : (∃t,Signal (wire f) t false) ↔ ∃m,f m=true := by
  constructor
  · intro g
    by_cases e : ∃m,f m=true
    · exact e
    obtain ⟨t,b⟩ := g
    have a (m : Nat) : f m=false := by
      cases h : f m with
      | false => rfl
      | true => exact (e ⟨m,h⟩).elim
    rw [idle a] at b
    exact (forever t false b).elim
  · rintro ⟨k,h⟩
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases e : ∃r,r<k ∧ f r=true
      · obtain ⟨r,l,g⟩ := e
        exact ih r l g
      refine ⟨_,(first (m:=k) (f:=f) ⟨h,?_⟩).1⟩
      intro r l
      cases g : f r with
      | false => rfl
      | true => exact (e ⟨r,l,g⟩).elim

end Field.Machine.Finite.Beacon
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
