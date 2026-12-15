import Rule30.TransitBellTrace
import Rule30.TransitFilmMiddleCheck

/-!
Exact phase of a suffix of the master trajectory. One finite
return test and exclusion of shorter returns suffice. Every
other pair of ages follows by advancing to that same return.
-/
namespace Rule30.Transit.Stride.Chime
open Rotor.Front.Pair.Compass
open HeadPilot (seed)
open Film.Hex (two)
open Ruler (frame)
open Packet (Has evolve)
open Plan.Packed (ones)

variable {d p t u : Nat}

def pulse (d : Nat) := 3 <<< d

theorem readPulse (d t i : Nat) :
    (evolve (pulse d) t).testBit i=frame two t (↑i-d) := by
  have h : Has two (-↑d) (i+1+2*t) (pulse d) := by
    intro j _
    change (ones 2 <<< d).testBit j=decide (0≤ -(d:Int)+↑j ∧ -(d:Int)+↑j<2)
    rw [Nat.testBit_shiftLeft,Plan.Packed.ones_bit,Bool.eq_iff_iff,
      Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff]
    omega
  exact (h.after (m:=i+1) t (Nat.le_refl _) i (by omega)).trans
    (by rw [frame,show -(d:Int)+t+i=↑i-d+↑t by omega])

theorem low (t : Nat) (j : Int) (l : j≤0) : frame two t j=frame seed t j := by
  rw [Film.Hex.replace t j l,HeadPilot.lower t j l]

theorem periodic (h : evolve (pulse d) p=pulse d) : Repeat two p (-↑d) := by
  intro j l
  have a := readPulse d p (j+d).toNat
  have b := readPulse d 0 (j+d).toNat
  rw [show ↑(j+↑d).toNat-(d:Int)=j by omega] at a b
  rw [h] at a
  rw [Ruler.origin] at b
  exact a.symm.trans b

theorem master (h : evolve (pulse d) p=pulse d) (e : 26 ∣ p*13) :
    Repeat seed (p*13) (-↑d) := by
  have a : Repeat seed 26 0 := HeadPilot.reset
  intro j l
  by_cases u : j≤0
  · rw [←low _ _ u,(periodic h).multiple 13 j l]
    simpa only [Ruler.origin] using low 0 j u
  obtain ⟨k,v⟩ := e
  rw [v]
  exact a.multiple k j (by omega)

theorem lower (h : evolve (pulse d) p=pulse d) (pos : 0<p)
    (first : ∀ i : Fin p, evolve (pulse d) i.val=pulse d → i.val=0)
    (e : ∀ j≥-(d:Int), frame seed t j=frame seed u j) : t%p=u%p := by
  have z : ∀ j>1, two j=false := by intro j b;rw [two,decide_eq_false (by omega)]
  have g : ∀ j≥-(d:Int), frame two t j=frame two u j := by
    intro j b
    by_cases l : j≤0
    · rw [low _ _ l,low _ _ l,e _ b]
    by_cases k : j=1
    · rw [k,(Pulse.dark z t).1,(Pulse.dark z u).1]
    rw [(Pulse.dark z t).2 _ (by omega),(Pulse.dark z u).2 _ (by omega)]
  let r := p-t%p
  let n := (u+r)%p
  have l : n<p := Nat.mod_lt _ pos
  have a : (t+r)%p=0%p := by
    have := Nat.mod_lt t pos
    rw [←Nat.mod_add_mod t,show t%p+r=p by unfold r;omega,Nat.mod_self,Nat.zero_mod]
  have b : (u+r)%p=n%p := (Nat.mod_mod _ p).symm
  have f : evolve (pulse d) n=pulse d := by
    apply Nat.eq_of_testBit_eq
    intro i
    have v := Ruler.same g r (↑i-d) (by omega)
    rw [←Ruler.add,←Ruler.add,(periodic h).same a _ (by omega),
      (periodic h).same b _ (by omega),←readPulse,←readPulse] at v
    exact v.symm
  have q : n=0 := first ⟨n,l⟩ f
  rw [q,←a] at b
  have c (v : Nat) : ((v+r)%p+t%p)%p=v%p := by
    have := Nat.mod_lt t pos
    rw [Nat.mod_add_mod,Nat.add_assoc,show r+t%p=p by unfold r;omega,Nat.add_mod_right]
  rw [←c t,←b,c]

theorem higher (e : ∀ j≥0, frame seed t j=frame seed u j) : t%13=u%13 := by
  have a : HeadPilot.five (frame seed t)=HeadPilot.five (frame seed u) := by
    unfold HeadPilot.five
    rw [e 7 (by decide),e 8 (by decide),e 9 (by decide),e 10 (by decide),e 11 (by decide)]
  rw [HeadPilot.display,HeadPilot.display] at a
  have h : ∀ i j : Fin 26, HeadPilot.pattern i.val=HeadPilot.pattern j.val →
      i.val%13=j.val%13 := by decide +kernel
  have b := h ⟨t%26,by omega⟩ ⟨u%26,by omega⟩
  simp only [HeadPilot.pattern,Nat.mod_mod] at b
  have := b a
  omega

end Rule30.Transit.Stride.Chime
