import Rule30.PentaTollSwiftBootIdle

/-! During an arbitrarily long silence, two frames of a single
restarted orbit agree through any fixed stretch of the east but
subsequently read different live pickups. The disagreement has a
connected path from beyond that stretch to site 220. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Short
open Literal (Token)
open Plan.Packed (pack pack_bit pack_lt)
open EyeLatch (Trail)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem view (w : List Token) (a d : Nat) (l : 0<d) :
    readout w (a+d)=if listen (a+d) then run (frame w a) (417222*d-344) 220 else false := by
  rw [readout,register,frame,←run_add,Nat.mul_add,Nat.add_sub_assoc (by omega)]

structure Delay (w : List Token) (width a b d : Nat) : Prop where
  separation : a<b ∧ b≤a+cycleLength*2^width
  delay : width<d ∧ d≤cycleLength*2^width+width+1
  controls : ∀k,listen (a+k)=listen (b+k)
  agree : ∀i : Int,i<8+↑width → frame w a i=frame w b i
  quiet : ∀k,k<d → readout w (a+k)=false ∧ readout w (b+k)=false ∧
    ∀i : Int,i<8 → frame w (a+k) i=frame w (b+k) i
  opened : listen (a+d)=true ∧ listen (b+d)=true
  low : run (frame w a) (417222*d-344) 220=false
  high : run (frame w b) (417222*d-344) 220=true
  source : ∃z : Int,8+↑width≤z ∧ z≤220+↑(417222*d-344) ∧ frame w a z≠frame w b z ∧
    Trail (frame w a) (frame w b) z (417222*d-344) 220

theorem memory {p : Two.CM.Table} {σ : Two.CM.State}
    (h : Match (encode p σ) (armed (encode p σ))) (t width : Nat) :
    ∃a b d,t≤a ∧ Delay (encode p σ) width a b d := by
  let w := encode p σ
  let m := cycleLength*2^width+width+1
  obtain ⟨j,l,hj,g⟩ := ending (readout w) (busy h) (pauses h) t m
  let bit (i k : Nat) := frame w (j+cycleLength*i) (8+↑k)
  obtain ⟨i,k,lt,le,s⟩ := Cascade.duplicate (2^width)
    (fun i => pack (bit i) width) (fun i => pack_lt _ _)
  have u := Nat.mul_lt_mul_of_pos_left lt positive
  have v := Nat.mul_le_mul_left cycleLength le
  let a := j+cycleLength*i
  let b := j+cycleLength*k
  let d := m-cycleLength*k
  have r1 : width<d := by unfold d m;omega
  have r2 : cycleLength*k+d=m := by unfold d m;omega
  have same (q : Nat) : listen (a+q)=listen (b+q) := by
    rw [show a+q=j+q+cycleLength*i by unfold a;omega,
      show b+q=j+q+cycleLength*k by unfold b;omega,listenAgain,listenAgain]
  have quiet (q : Nat) (z : q<d) :
      readout w (a+q)=false ∧ readout w (b+q)=false ∧
        ∀y : Int,y<8 → frame w (a+q) y=frame w (b+q) y := by
    refine ⟨?_,?_,EyeLatch.agreement (idle g i q (by omega)) (idle g k q (by omega))⟩
    · rw [show a+q=j+(cycleLength*i+q) by unfold a;omega,g _ (by omega)]
    rw [show b+q=j+(cycleLength*k+q) by unfold b;omega,g _ (by omega)]
  have common (y : Int) (z : y<8+↑width) : frame w a y=frame w b y := by
    by_cases f : y<8
    · exact (quiet 0 (by omega)).2.2 _ f
    have r := congrArg (fun g : Nat => g.testBit (y-8).toNat) s
    simp only [pack_bit,decide_eq_true (by omega : (y-8).toNat<width),Bool.true_and,bit,
      show (8:Int)+↑(y-8).toNat=y by omega] at r
    exact r
  have hb : readout w (b+d)=true := by rw [show b+d=j+m by unfold b;omega,hj]
  have ha : readout w (a+d)=false := by
    rw [show a+d=j+(cycleLength*i+d) by unfold a;omega,g _ (by omega)]
  rw [view _ _ _ (by omega)] at hb ha
  have ea : listen (b+d)=true := by
    apply Decidable.byContradiction
    intro f
    rw [if_neg f] at hb
    exact Bool.false_ne_true hb
  rw [if_pos ea] at hb
  rw [if_pos ((same d).trans ea)] at ha
  refine ⟨a,b,d,by unfold a;omega,⟨⟨by unfold a b;omega,by unfold a b;omega⟩,
    ⟨r1,by unfold d m;omega⟩,same,common,quiet,⟨(same d).trans ea,ea⟩,ha,hb,?_⟩⟩
  obtain ⟨z,diff,path⟩ := EyeLatch.follows (show run (frame w a) (417222*d-344) 220≠
    run (frame w b) (417222*d-344) 220 by rw [ha,hb];decide)
  have := EyeLatch.bounds path
  exact ⟨z,Int.le_of_not_gt (fun f => diff (common _ f)),by omega,diff,path⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Short
