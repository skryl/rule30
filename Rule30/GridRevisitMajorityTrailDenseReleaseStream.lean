import Rule30.GridRevisitMajorityTrailDenseReleaseOrbit
import Rule30.BobbinLogicTailBoundaryPulseFeed

/-!
The generated NOR controls every following NAND and the original 512-state dynamics keep running. Eventually repeating operands give common ultimately periodic exteriors.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail.Release
open Nand.Stream (Ops code)
set_option maxRecDepth 12000

def board (a b : Bool) (f : Ops) := seed a b (Meet.stock f)

theorem position (a b : Bool) (f : Ops) (k : Nat) :
    Nand.Ready (steps (board a b f) (655+1063*k)) (583+1599*k)
      (Nand.Stream.state f (!b && !a) k) (code f k) := by
  obtain ⟨m,d⟩:=drive a b (Meet.stock f)
  have e:=Nand.write (by decide) m d
  have u:=Nand.Stream.restart (by decide) e k
  rw [←steps_add,←steps_add,Nat.zero_add] at u
  simpa only [board,Nat.zero_add,←Nat.add_assoc] using u

theorem read (a b : Bool) (f : Ops) (k : Nat) :
    Rule30.run (input a b (Meet.stock f)) (655+1063*k) (72-536*(k:Int))=
      Nand.Stream.state f (!b && !a) k := by
  have e:=(position a b f k).bit
  rw [←run_eq,atTime,Cascade.frame,Int.zero_add,
    show (↑(655+1063*k:Nat)-↑(583+1599*k:Nat):Int)=72-536*↑k by omega] at e
  exact e

theorem finite (a b : Bool) (f : Ops) (k : Nat) {s : Tape}
    (h : ∀i<61+1599*k,s i=Meet.stock f i) :
    Rule30.run (input a b s) (655+1063*k) (72-536*(k:Int))=
      Nand.Stream.state f (!b && !a) k := by
  obtain ⟨m,d⟩:=drive a b s
  have p:=Meet.registerPrefix f k (by decide) m (by rw [d];exact h)
  rw [←steps_add,←Nat.add_assoc,←run_eq,atTime,Cascade.frame,Int.zero_add,
    show (↑(613+42+1063*k:Nat)-↑(523+60+1599*k:Nat):Int)=72-536*↑k by omega] at p
  exact p

theorem edited (a b v z : Bool) (f : Ops) (k : Nat) :
    steps (secondEdit (board a b f) v z) (399+1063*k) (583+1599*k)=
      Nand.Stream.state f z k := by
  obtain ⟨m,d⟩:=witness a b v z (Meet.stock f)
  have p:=Meet.registerPrefix f k (by decide) m (by rw [d];intros;rfl)
  rw [←steps_add,←Nat.add_assoc] at p
  exact p

theorem stock (a b : Bool) (f : Ops) (k : Nat) :
    drop (steps (board a b f) (655+1063*k)) (584+1599*k)=drop (Nand.socket false (code f k)) 1 := by
  funext i
  have z := congrFun (position a b f k).stock (1+i)
  rw [Nand.socket,Pair.BoundaryPin.pin,if_neg (by omega : 1+i≠0)] at z
  rw [drop,show 584+1599*k+i=583+1599*k+(1+i) by omega]
  exact z

theorem periodic (f : Ops) (j r : Nat) (l : j<r) (e : ∀i,f (r+i)=f (j+i)) :
    ∃b p : Nat,0<p ∧ ∀a c, (∀i : Int,0<i → input a c (Meet.stock f) i=false) ∧
      ∀i : Int,i≤ -↑b → input a c (Meet.stock f) (i-↑p)=input false false (Meet.stock f) i := by
  have h:=stock false false f r
  rw [Nand.Stream.same e,←stock false false f j] at h
  obtain ⟨k,g⟩:=Nat.exists_eq_add_of_le (show 584+1599*j≤584+1599*r by omega)
  rw [g] at h
  obtain ⟨b,p,pos,_,t⟩:=Renew.periodic (show 655+1063*j≤655+1063*r by omega)
    (show 0<k by omega) h
  refine ⟨b+386,p,pos,?_⟩
  intro a c
  refine ⟨fun i u=>if_pos u,?_⟩
  intro i hi
  rw [same a c false false _ _ (by omega) (by omega),input,RingScan.row,RingScan.row,
    if_neg (by omega),if_neg (by omega),show (-(i-↑p)).toNat=(-i).toNat+p by omega]
  exact t _ (by omega)

end Trail.Release

end Rule30.Grid.Revisit.Majority
