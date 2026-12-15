import Rule30.DoubleTapeQuadLoop
import Rule30.DoubleTapeThreeReportFinite

/-! Check the raw input prefix of a dense control tape by replaying the
packed commands forwards. Recovery fixes the prefix for every suffix. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Seal
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false

def check : List Nat → Nat → Bool
  | [],_ => true
  | q::qs,w =>
    ((w >>> (19*qs.length)) &&& 524287 == q) && check qs (evolve w 13)

variable {qs : List Nat} {x y : Row} {w : Nat}

theorem recover (h : Packed x (-↑(19*qs.length:Nat)) w)
    (ok : qs.all Dense.safe=true) (e : check qs w=true) (y : Row) :
    Pins x (19*qs.length) (Dense.load qs y) := by
  induction qs generalizing x w with
  | nil => intro j lo hi;simp at lo;omega
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [check,Bool.and_eq_true,beq_iff_eq] at e
    have safe := Dense.shielded ok.1
    obtain ⟨a,b⟩ := Routing.Op.ready safe (Dense.load qs y)
    have p : (Dense.cmd q).Present x := by
      change Rule30.Packet.Has x (-19) 19 q
      intro i hi
      rw [←e.1,Nat.testBit_and,Nat.testBit_shiftRight,show (524287:Nat)=Rule30.Plan.Packed.ones 19 by rfl,
        Rule30.Plan.Packed.ones_bit,decide_eq_true hi,Bool.and_true]
      rw [List.length_cons] at h
      rw [show (-19:Int)+↑i= -↑(19*(qs.length+1):Nat)+↑(19*qs.length+i:Nat) by omega,h]
    have v : Packed ((Dense.cmd q).turn x) (-↑(19*qs.length:Nat)) (evolve w 13) := by
      intro i
      have f := h.after 13 i
      rw [List.length_cons,frame] at f
      change run x 13 (-↑(19*qs.length:Nat)+↑i+13-19)=_
      rwa [show -↑(19*qs.length:Nat)+↑i+13-19= -↑(19*(qs.length+1):Nat)+↑i+13 by omega]
    have z := ih v ok.2 e.2
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,Dense.load]
    exact Routing.Op.recover safe p a (fun i lo hi => (z i lo hi).trans (b i hi).symm)

def image (n w : Nat) : Row := fun j => w.testBit (j+↑n).toNat

theorem image.filled (n w : Nat) : Packed (image n w) (-↑n) w := by
  intro i
  rw [image,show (-↑n+↑i+↑n:Int).toNat=i by omega]

theorem fixed {n : Nat} (h : Three.Down x (Dense.load qs y)) (s : qs.all Dense.safe=true)
    (p : check qs w=true) (len : n=19*qs.length) : Fits x (-2-↑n) n w := by
  subst n
  have a := recover (image.filled _ _) s p y
  intro i hi
  have e := (h (-↑(19*qs.length:Nat)+↑i) (by omega)).trans
    (a _ (by omega) (by omega)).symm
  rwa [shift,show -↑(19*qs.length:Nat)+↑i+ -2= -2-↑(19*qs.length:Nat)+↑i by omega,image,
    show (-↑(19*qs.length:Nat)+↑i+↑(19*qs.length:Nat):Int).toNat=i by omega] at e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Seal
