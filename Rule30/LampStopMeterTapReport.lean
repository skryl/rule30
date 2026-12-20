import Rule30.LampStopMeterTapRead

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 22000000

/-!
The first local report after a diagnostic edit. The full trace through
that word is certified from the initial row, including windows that
straddle the change. The unmodified orbit is handled separately.
-/

namespace Field.Machine.Finite.Beacon.Tap
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

def Entry (x : Row) (e i : Nat) (c : Bool) :=
  ∀d : Nat,∃n : Nat,d≤n ∧ 2≤n ∧ Running (line x (n+e)) n i c

def Installed (x : Row) (e : Nat) (u : List Bool) :=
  e=20+width u ∧ ∀n : Nat,drop (line x (n+e)) n=prefixTape u Ripple.tail

structure Effect (x : Row) (e i : Nat) (c : Bool) (m : Nat) (b : Bool) : Prop where
  pin : pixel x e i=(!c)
  through : ∀t≤due 5 m b,observed x e i t=(beat 0 t ^^ decide (t=due 5 m b))
  first : First (edit x e i) (due 5 m b-moment i-7) b

variable {x : Row} {u w : List Bool} {n e i k m : Nat} {b c : Bool}

theorem event (r : i<m)
    (h : ∀t≤due 5 m b,observed x e i t=(beat 0 t ^^ decide (t=due 5 m b))) :
    First (edit x e i) (due 5 m b-moment i-7) b := by
  have l : moment i+7≤due 5 m b := by unfold moment due;omega
  have g (t : Nat) (z : moment i+t≤due 5 m b) :
      Rule30.run (edit x e i) t 0=(beat 0 (moment i+t) ^^ decide (moment i+t=due 5 m b)) := by
    have a := h _ z
    rw [observed,if_neg (by omega),Nat.add_sub_cancel_left] at a
    exact a
  constructor
  · intro j
    have p : ∀d : Bool,∀ r : Fin 8,
        (beat 0 (5+10*d.toNat+r.val) ^^ decide (r.val=7))=(codeword d).testBit r.val := by
      decide +kernel
    rw [g _ (by omega),←p b j,beat,beat,
      show (moment i+(due 5 m b-moment i-7+j.val)+24*0)%30=(5+10*b.toNat+j.val+24*0)%30 by
        unfold due at *;omega]
    simp [show moment i+(due 5 m b-moment i-7+j.val)=due 5 m b ↔ j.val=7 by omega]
  · intro s a d hit
    have blocked : ∀u : Fin 30,∀v : Bool,¬∀r : Fin 8,
        beat 0 (u.val+r.val)=(codeword v).testBit r.val := by decide +kernel
    apply blocked ⟨(moment i+s)%30,by omega⟩ d
    intro j
    have z := hit j
    rw [g _ (by omega),decide_eq_false (by omega : moment i+(s+j.val)≠due 5 m b),
        Bool.xor_false] at z
    rw [←z,beat,beat]
    exact congrArg (pattern 0).testBit (by dsimp only;omega)

theorem effect (p : Entry x e i c) (s : Installed x e (u++w))
    (g : Gate u k) (r : Works (register (!c)) (register b) w m) :
    Effect x e i c (i+k+m) b := by
  have edge := s.1
  rw [count] at edge
  have l := g.size
  have a := g.live
  have y : ∀t≤due 5 (i+k+m) b,observed x e i t=
      (beat 0 t ^^ decide (t=due 5 (i+k+m) b)) := by
    intro t ht
    obtain ⟨n,large,hn,h⟩ := p (2*t)
    obtain ⟨_,j,v,z⟩ := cross g r hn h (s.2 n)
    rw [count] at j v z
    by_cases prior : t<12*(i+k)
    · have f := wait j v (t:=t) (by omega)
      rw [show n+(width u+width w)+20+t=n+e+t by omega,physical _ _ _ _ (by omega),
        show (↑(n+e:Nat):Int)+↑t-↑(n+e+t:Nat)=0 by omega] at f
      rw [intact _ (by unfold site moment;omega),
        decide_eq_false (by unfold due;omega : t≠due 5 (i+k+m) b),Bool.xor_false,f]
    have f := laterRead (by omega) z (by omega) ht
    rw [←steps_add,show 12*k-6+(t-12*(i+k))=t-moment i by unfold moment;omega,
      show n+(width u+width w)+20+t=n+e+t by omega,
      physicalChange _ _ _ _ _ _ (by unfold moment;omega),
      show (↑(n+e:Nat):Int)+↑(moment i+(t-moment i):Nat)-↑(n+e+t:Nat)=0 by
        unfold moment;omega] at f
    rw [observed,if_neg (by unfold moment;omega),f,answer,beat,beat,
      show (t+24*5)%30=(t+24*0)%30 by omega]
  refine ⟨?_,y,event (by omega) y⟩
  obtain ⟨n,large,hn,h⟩ := p (2*moment i)
  have f := (cross g r hn h (s.2 n)).1
  rw [←steps_add,physical _ _ _ _ (by unfold moment at *;omega),
    show (↑(n+e:Nat):Int)+↑(12*i+6:Nat)-↑(n+2:Nat)=site e i by unfold site moment;omega] at f
  exact f

end Field.Machine.Finite.Beacon.Tap
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
