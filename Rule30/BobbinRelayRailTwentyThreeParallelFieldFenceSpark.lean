import Rule30.BobbinRelayRailTwentyThreeParallelFieldFenceRun

/-!
Both possible underflows break the same heartbeat on the same
straight line. A total of one breaks it at local time 520. A total
of three breaks it at 547, seven ticks into the next nominal command.
-/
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

def before := parse "000111011100011"

theorem splitDebit : tail .down=before++[true,false] := rfl
theorem location : width before=258 := rfl

theorem toEdge : Works (total 1) (register true) before 13 :=
  Link.e15.follow (Link.e35.follow (Link.e0.follow (Link.e54.follow
    (Link.e54.follow (Link.e54.follow (Link.e23.follow (Link.e45.follow
    (Link.e45.follow (Link.e46.follow (Link.e10.follow (Link.e35.follow
    (Link.e2.follow (Link.e94.follow Link.e94)))))))))))))

theorem fired (f : Mark x n (register true)) (d : drop x n=prefixTape [true,false] s) :
    ¬Echo x 4 (n+12) := by
  rw [prefixTape] at d
  have g : Window x n (18+2) (raw true).testBit := (Stage.unpack d).1
  rw [Echo,read f.future g (by decide) (by decide),read f.future g (by decide) (by decide)]
  decide +kernel

theorem one (hn : 2≤n) (f : Mark x n (total 1)) (d : drop x n=prefixTape (tail .down) s)
    (v : Stable s) : ¬Echo x 160 (n+270) := by
  rw [splitDebit,loadAppend] at d
  obtain ⟨⟨p,l⟩,_⟩ := toEdge hn f d (prepend _ v)
  rw [location] at p l
  have z := fired p l
  unfold Echo at *
  rw [←steps_add,←steps_add,Nat.add_assoc] at z
  exact z

def lead : Nat := 0x3e28+2^14*0x3e28
theorem leading (a b : Bool) (op : Mode) (d : drop x n=prefixTape (command a b op) s) :
    Window x n (26+2) lead.testBit := by
  have p : ∃w,command a b op=[false,false]++w := by
    cases a <;> exact ⟨_,rfl⟩
  obtain ⟨w,l⟩ := p
  rw [l,loadAppend] at d
  intro i h
  change drop x n i=_
  have g : ∀j : Fin 28,prefixTape [false,false] empty j.val=lead.testBit j.val := by decide +kernel
  rw [d,Field.early _ _ empty i (by exact h)]
  exact g ⟨i,h⟩

theorem three (f : Mark x n (register true)) (d : Window x n (26+2) lead.testBit) :
    ¬Echo x 7 (n+18) := by
  rw [Echo,read f.future d (by decide) (by decide),read f.future d (by decide) (by decide)]
  decide +kernel

end Field.Fence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
