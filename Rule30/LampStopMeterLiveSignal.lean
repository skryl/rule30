import Rule30.LampStopMeterLiveRun
import Rule30.LampStopMeterDispatchEdit

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 16000000

/-!
An intrinsic first report, in both runs, with all times measured
from the same starting row. Curves through the edited instant are
covered by the same local exclusion test.
-/
namespace Field.Machine.Finite.Beacon.Charge
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

def pin (e i : Nat) := Beacon.Dispatch.site e (moment i) 53
def read (x : Row) (e i : Nat) := run x (moment i) (pin e i)
def observed (x : Row) (e i : Nat) := Beacon.Dispatch.diagnostic x (moment i) (pin e i) (!read x e i)

structure Outcome (x : Row) (e i : Nat) (c b : Bool) (m : Nat) (z : Bool) : Prop where
  result : First x (due 5 (i+toll b c+m) z-7) z
  generated : read x e i=(c && b)
  effect : Beacon.Dispatch.Report (observed x e i) ⟨z,i+toll (!b) c+m⟩

variable {x : Row} {i e m : Nat} {z c b : Bool} {w : List Bool}

theorem heard {y : Nat → Bool} (h : ∀t≤due 5 m z,
    y t=(beat 0 t ^^ decide (t=due 5 m z))) :
    Beacon.Dispatch.Report y ⟨z,m⟩ := by
  have a := show (due 5 m z)%30=12+10*z.toNat by cases z <;> simp [due] <;> omega
  have p : ∀d : Bool,∀ r : Fin 8,
      (beat 0 (5+10*d.toNat+r.val) ^^ decide (r.val=7))=(codeword d).testBit r.val := by
    decide +kernel
  simp only [Beacon.Dispatch.Report]
  constructor
  · intro r
    rw [h _ (by omega),←p z r,beat,beat,
      show (due 5 m z-7+r.val+24*0)%30=(5+10*z.toNat+r.val+24*0)%30 by omega]
    simp [show due 5 m z-7+r.val=due 5 m z ↔ r.val=7 by omega]
  intro u e b hit
  have g : ∀j : Fin 30,∀d : Bool,¬∀r : Fin 8,
      beat 0 (j.val+r.val)=(codeword d).testBit r.val := by decide +kernel
  apply g ⟨u%30,by omega⟩ b
  intro r
  have t := hit r
  rw [h _ (by omega),decide_eq_false (by omega : u+r.val≠due 5 m z),Bool.xor_false] at t
  rw [←t,beat,beat]
  exact congrArg (pattern 0).testBit (by dsimp only;omega)

theorem physicalChange (x : Row) (e i n u j : Nat) (a : 2*(moment i+u)≤j) :
    steps (changed (line x (n+e)) n i) u j=
    run (Beacon.Dispatch.set (run x (moment i)) (pin e i) (!read x e i)) u
      (↑(n+e:Nat)+↑(moment i+u:Nat)-↑j) := by
  induction u generalizing j with
  | zero =>
    rw [steps,changed,RingScan.replace,Rule30.run,Beacon.Dispatch.set]
    by_cases h : j=n+53
    · subst j
      rw [if_pos rfl,if_pos (by unfold pin Beacon.Dispatch.site;omega),physical _ _ _ _ (by omega),read,pin,Beacon.Dispatch.site]
      congr 2
      omega
    rw [if_neg h,if_neg (by unfold pin Beacon.Dispatch.site;omega),physical _ _ _ _ (by omega)]
    rfl
  | succ u ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤j by omega)
    rw [Nat.add_comm 2 j,steps,push,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      Rule30.run,Rule30.step,localRule]
    congr 1
    · congr 1; omega
    · congr 1 <;> congr 1 <;> omega

theorem through (p : Tap.Entry x e i c) (s : Tap.Installed x e (word b++w))
    (r : Works (register c) (register z) w m) :
    ∀t≤due 5 (i+toll (!b) c+m) z,observed x e i t=
      (beat 0 t ^^ decide (t=due 5 (i+toll (!b) c+m) z)) := by
  have edge := s.1
  rw [count,(sizes b).2.2] at edge
  intro t ht
  obtain ⟨n,l,a,h⟩ := p (2*t)
  obtain ⟨_,j,v,y,q⟩ := onward a h (s.2 n) r
  rw [observed,Beacon.Dispatch.diagnostic]
  by_cases prior : t<moment i
  · have g := Tap.wait v y (t:=t) (by unfold moment base toll at *;omega)
    rw [show n+172+width w+20+t=n+e+t by omega,physical _ _ _ _ (by omega),
      show (↑(n+e:Nat):Int)+↑t-↑(n+e+t:Nat)=0 by omega] at g
    rw [if_pos prior,decide_eq_false (by unfold moment base at prior;unfold due toll;omega :
      t≠due 5 (i+toll (!b) c+m) z),Bool.xor_false,g]
  have m' : i+toll (!b) c+m=i+3+(6+(c && !b).toNat+m) := by unfold toll;omega
  rw [m'] at ht ⊢
  have f := Tap.laterRead (by omega) q (by unfold moment base at prior;omega) ht
  rw [show t-12*(i+3)=7+(t-moment i) by unfold moment base at *;omega,steps_add,j,
    show n+172+width w+20+t=n+e+t by omega,
    physicalChange _ _ _ _ _ _ (by omega),
    show (↑(n+e:Nat):Int)+↑(moment i+(t-moment i):Nat)-↑(n+e+t:Nat)=0 by omega] at f
  rw [if_neg prior,f,answer,beat,beat,show (t+24*5)%30=(t+24*0)%30 by omega]

theorem effect (p : Tap.Entry x e i c) (s : Tap.Installed x e (word b++w))
    (r : Works (register c) (register z) w m) :
    Outcome x e i c b m z := by
  have edge := s.1
  rw [count,(sizes b).2.2] at edge
  constructor
  · apply recognize
    · intro j l
      have t := endStock (s.2 0)
      rw [count,(sizes b).2.2] at t
      have g := congrFun t (20-j).toNat
      rw [drop,line,show (↑(0+e:Nat):Int)-↑(0+(172+width w)+(20-j).toNat:Nat)=j by omega] at g
      rw [g,wallpaper,show (-j%20).toNat=(20-j).toNat%20 by omega]
      have k : ∀u : Fin 20,picture u 0=(Ripple.code true false).testBit u := by decide +kernel
      exact (k ⟨(20-j).toNat%20,by omega⟩).symm
    intro d
    obtain ⟨n,l,a,h⟩ := p d
    have t := transfer (Works.follow (action b c) r) a h (s.2 n) Ripple.stable
    rw [count,(sizes b).2.2,←Nat.add_assoc i,
      show n+e=n+(172+width w)+20 by omega] at t
    exact ⟨_,by omega,by omega,t⟩
  · obtain ⟨n,l,a,h⟩ := p (2*moment i)
    have t := (onward a h (s.2 n) r).1
    rw [physical _ _ _ _ (by omega),
      show (↑(n+e:Nat):Int)+↑(moment i)-↑(n+53:Nat)=pin e i by unfold pin Beacon.Dispatch.site;omega] at t
    exact t
  exact heard (through p s r)

end Field.Machine.Finite.Beacon.Charge
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
