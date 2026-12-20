import Rule30.BobbinRelayRailTwentyThreeParallelFieldFenceSpark

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Fence
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k t r l m h : Nat} {u v z : Trace} {w p : List Bool} {a b c : Bool}

theorem oneStage (hn : 2≤n) (f : Mark x n (register c))
    (d : drop x n=prefixTape (command a b .down) s) (v : Stable s)
    (e : c.toNat+a.toNat+b.toNat=1) : ¬Echo x 508 (n+778) := by
  rw [command,loadAppend] at d
  obtain ⟨⟨z,r⟩,_⟩ :=
    Works.follow (readFirst c a) (readSecond c a b) hn f d (prepend _ v)
  have l := spans a b
  rw [along,l.1,l.2.1,e] at z
  rw [along,l.1,l.2.1] at r
  have p := one (by omega) z r v
  unfold Echo at *
  rw [←steps_add,←steps_add,Nat.add_assoc] at p
  exact p

theorem threeStage (hn : 2≤n) (f : Mark x n (register true))
    (d : drop x n=prefixTape (command true true .down) s) (v : Stable s)
    (g : Window s 0 (26+2) lead.testBit) : ¬Echo x 535 (n+818) := by
  obtain ⟨⟨z,r⟩,_⟩ := execute true true true .down hn f d v
  rw [(shape _ _ _).2] at z r
  have z' : Mark (steps x 528) (n+800) (register true) := z
  have h := three z' (by
    intro i u
    exact (congrFun r i).trans (by simpa using g i u))
  unfold Echo at *
  rw [←steps_add,←steps_add,Nat.add_assoc] at h
  exact h

variable (a b : Bits) (f : Meter.Program) (c : Bool)

theorem leadingSupply (j : Nat) : Window (Meter.supply a b f j) 0 (26+2) lead.testBit := by
  apply leading (a j) (b j) (f j) (s:=Meter.supply a b f (j+1))
  rw [←Meter.unpack]
  funext i
  change Meter.supply a b f j (0+i)=_
  rw [Nat.zero_add]

theorem firstFail (j : Nat) (e : Meter.Safe a b f c j)
    (u : ¬Legal (Meter.value a b f c j) (f j) (out c a b j)) :
    let x := Meter.tape a b f c
    ¬Echo x (540*j+508) (16+800*j+778) ∨ ¬Echo x (540*j+535) (16+800*j+818) := by
  obtain ⟨p,d⟩ := Meter.position a b f c j e
  have s := d.trans (Meter.unpack _ _ _ _)
  have r := Meter.steady a b f (j+1)
  have l : f j=.down ∧ out c a b j=true ∧ Meter.value a b f c j=0 := by
    simp [Legal] at u
    exact ⟨u.1,u.2.1,by omega⟩
  rw [l.1] at s
  rw [l.2.2] at p
  have z : Mark (steps (Meter.tape a b f c) (540*j)) (16+800*j)
      (register (carries c a b j)) := p.mark
  have v : ∀x y z : Bool,sum x y z=true →
      x.toNat+y.toNat+z.toNat=1 ∨ (x=true ∧ y=true ∧ z=true) := by decide
  rcases v (carries c a b j) (a j) (b j) l.2.1 with h|⟨h,k,i⟩
  · left
    rw [Echo,Nat.add_assoc (540*j),steps_add,steps_add]
    exact oneStage (by omega) z s r h
  right
  rw [h] at z
  rw [k,i] at s
  rw [Echo,Nat.add_assoc (540*j),steps_add,steps_add]
  exact threeStage (by omega) z s r (leadingSupply _ _ _ _)

end Field.Fence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
