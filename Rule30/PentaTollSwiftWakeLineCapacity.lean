import Rule30.PentaTollSwiftWakeLineQueue

/-!
All words of the given width occur as generated payloads. The input
itself is incremented, digit by digit, on the stationary packet. The
finite block between moving rays −139074 n and 7 distinguishes every
pair of different payloads at every tick, including the whole gap
between sending and receiving.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Line
open Rotor.Front.Pair.Compass.Pulse (dark)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def number (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => number f n+2^n*(f n).toNat

theorem arithmetic (w : List Bool) (n : Nat) :
    number (sum w) n+2^n*(carry w n).toNat=number (bit w) n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [number,number,Nat.pow_succ,carry,sum]
    cases a : carry w n <;> cases b : bit w n <;>
      simp [a,b] at ih ⊢ <;> omega

theorem generated (w : List Bool) (m : Nat) :
    number (wire w m) w.length+2^w.length*(carry w w.length).toNat =
      number (bit w) w.length+1 := by
  have g (n : Nat) (l : n≤w.length) : number (wire w m) n=number (sum w) n := by
    induction n with
    | zero => rw [number,number]
    | succ n ih =>
      rw [number,number,ih (by omega),(written (j:=n) (w:=w) (by omega) m).2]
  rw [g _ (by omega),arithmetic]

private theorem extendsCarry (w : List Bool) (b : Bool) (j : Nat) (l : j≤w.length) :
    carry (w++[b]) j=carry w j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [carry,carry,ih (by omega),bit,List.getElem?_append_left (by omega),bit]

/-- Surjectivity is a proof about the family. Its construction of a
preimage is not part of the Rule 30 input encoder. -/
theorem onto (n : Nat) (f : Nat → Bool) :
    ∃ w : List Bool,w.length=n ∧ ∀ j,j<n → sum w j=f j := by
  induction n with
  | zero => exact ⟨[],rfl,fun j l => by omega⟩
  | succ n ih =>
    obtain ⟨w,e,g⟩ := ih
    let b := carry w n ^^ f n
    refine ⟨w++[b],by simp [e],?_⟩
    intro j l
    rw [sum,extendsCarry _ _ _ (by omega),bit]
    by_cases a : j=n
    · rw [a,List.getElem?_append_right (by omega),e,Nat.sub_self]
      change (carry w n ^^ (carry w n ^^ f n))=f n
      simp
    rw [List.getElem?_append_left (by omega)]
    exact g _ (by omega)

theorem payload (n : Nat) (f : Nat → Bool) :
    ∃ w : List Bool,w.length=n ∧ ∀ m j,j<n →
      run (node w m) (send j+2) 5=f j ∧
      wire w m j=f j ∧ wire w (m+1) j=f j ∧
      run (seed w) (date w (m+1) j+1) (place w (m+1)+1)=(!f j) := by
  obtain ⟨w,e,p⟩ := onto n f
  refine ⟨w,e,?_⟩
  intro m j l
  have a : j<w.length := by omega
  have u := (written a m).2.trans (p j l)
  have g := arrival a m
  exact ⟨(written a m).1.symm.trans u,u,g.1.trans u,g.2.trans (congrArg Bool.not u)⟩

/-- The same finite moving block contains enough information at every
time, even when no new operations are being attempted at a station. -/
theorem retained {w v : List Bool} (e : w.length=v.length) {j : Nat}
    (l : j<w.length) (d : sum w j≠sum v j) (t : Nat) :
    ∃ i : Int,↑t-↑(duration w.length)≤i ∧ i≤↑t+7 ∧
      run (seed w) t i≠run (seed v) t i := by
  have a : seed w≠seed v := by
    intro z
    have f := (written l 0).2
    have g := (written (w:=v) (j:=j) (by omega) 0).2
    rw [wire,date,place,e,z] at f
    exact d (f.symm.trans g)
  have u (i : Int) (b : i>7) : seed w i=seed v i :=
    (clear w i b).trans (clear v i b).symm
  obtain ⟨i,h⟩ := exists_rightmost a u
  have left : -↑(duration w.length)≤i := by
    apply Int.le_of_not_gt
    intro g
    apply h.1
    rw [seed,seed,if_pos g,if_pos (by rw [←e];exact g)]
  have right : i≤7 := Int.le_of_not_gt (fun z => h.1 (u i z))
  exact ⟨i+t,by omega,by omega,(h.after t).1⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Line
