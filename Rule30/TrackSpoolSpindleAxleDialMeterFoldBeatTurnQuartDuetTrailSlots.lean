import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetTrail

/-!
An explicit short schedule for the leading wave, covering both
transient states and the whole recurrent eight-phase western edge.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Trail
open Ruler (frame)
open BlockCut (leftIter)
set_option maxHeartbeats 22000000
set_option maxRecDepth 6200

def test (z i : Nat) (v : Bool) :=
  decide (i+3<37) && (z.testBit i ^^ v) && z.testBit (i+1) &&
    (z.testBit (i+2) || z.testBit (i+3))

theorem periodic : ∀b,∀k:Fin 60,∀a:Fin 2,∀v,∃s:Fin 17,
    test (leftIter (phase b k.val) s.val) (a.val+2*s.val) v=true := by
  have q : ∀b,∀k:Fin 60,∀a:Fin 2,∀v,(List.range 17).any
      (fun s=>test (leftIter (phase b k.val) s) (a.val+2*s) v)=true := by decide +kernel
  intro b k a v
  obtain ⟨s,l,u⟩ := List.any_eq_true.mp (q b k a v)
  exact ⟨⟨s,List.mem_range.mp l⟩,u⟩

theorem literal : ∀b,∀a:Fin 7,∀v,∃s:Fin 13,
    test (leftIter (word b) s.val) (a.val+2*s.val) v=true := by
  have q : ∀b,∀a:Fin 7,∀v,(List.range 13).any
      (fun s=>test (leftIter (word b) s) (a.val+2*s) v)=true := by decide +kernel
  intro b a v
  obtain ⟨s,l,u⟩ := List.any_eq_true.mp (q b a v)
  exact ⟨⟨s,List.mem_range.mp l⟩,u⟩

theorem fires {b v : Bool} {z t i : Nat} (h : BlockCut.Has (row b) 2 t z 37)
    (u : test z i v=true) :
    Issued (frame (row b) t) (2-2*↑t+↑i) v := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at u
  obtain ⟨⟨⟨a,d⟩,e⟩,g⟩ := u
  have k' (j : Nat) (l : j≤3) :
      frame (row b) t (2-2*↑t+↑i+↑j)=z.testBit (i+j) := by
    rw [frame,←h (i+j) (by omega),BlockCut.along,show
      (2:Int)-2*↑t+↑i+↑j+↑t=2-↑t+↑(i+j) by omega]
  have f := k' 0 (by decide)
  simp only [Int.natCast_zero,Int.add_zero,Nat.add_zero] at f
  refine ⟨f.trans ((by decide : ∀a b:Bool,(a ^^ b)=true → a=(!b)) _ _ d),
    (k' 1 (by decide)).trans e,?_⟩
  have a2 := k' 2 (by decide)
  have a3 := k' 3 (by decide)
  rw [←a2,←a3] at g
  exact g

theorem fresh (b : Bool) (n : Nat) (a : Fin 2) (v : Bool) :
    ∃t,n≤t ∧ t≤n+16 ∧ Issued (frame (row b) t) (2-2*↑n+↑a.val) v := by
  obtain ⟨k,h⟩ := finite b n
  obtain ⟨s,e⟩ := periodic b k a v
  have r := fires (h.later (edge b) s.val) e
  rw [show (2:Int)-2*↑(n+s.val)+↑(a.val+2*s.val)=2-2*↑n+↑a.val by omega] at r
  exact ⟨n+s.val,by omega,by omega,r⟩

theorem delivered (b : Bool) (r : Int) (l : r≤8) (v : Bool) :
    ∃t,t≤(3-r).toNat/2+16 ∧ Issued (frame (row b) t) r v := by
  by_cases e : 2≤r
  · let a : Fin 7 := ⟨(r-2).toNat,by omega⟩
    obtain ⟨s,u⟩ := literal b a v
    have k := fires ((launch b).later (edge b) s.val) u
    rw [Nat.zero_add,show (2:Int)-2*↑s.val+↑(a.val+2*s.val)=r by dsimp [a];omega] at k
    exact ⟨s.val,by omega,k⟩
  let n := (3-r).toNat/2
  let a : Fin 2 := ⟨(r-2+2*↑n).toNat,by dsimp [n];omega⟩
  obtain ⟨t,_,u,h⟩ := fresh b n a v
  rw [show (2:Int)-2*↑n+↑a.val=r by dsimp [a,n];omega] at h
  exact ⟨t,u,h⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet.Trail
