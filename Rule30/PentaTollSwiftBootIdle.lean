import Rule30.PentaTollSwiftBootPressure

/-! Equal phases during silent return groups. After the restart
the control, the supply and the header address all repeat after
cycleLength groups. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Short
open Literal (Token)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def frame (w : List Token) (j : Nat) := run (armed w) (417222*j)
def before (w : List Token) (j : Nat) :=
  carry (control cards) (receive cards (menu w) (board w)) (n w+3*j)

theorem controlAgain (i r : Nat) : cards (i+Nine.fixed.period*r)=cards i := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.mul_succ,←Nat.add_assoc,periodic.2.2,ih]

theorem listenAgain (i r : Nat) : listen (i+cycleLength*r)=listen i := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.mul_succ,←Nat.add_assoc,cycleLength,shift];exact ih

theorem faceAgain (w : List Token) (j r : Nat) :
    let i := n w+3*(j+cycleLength*r)
    supply cards (menu w) i=supply cards echo (3*j) ∧
    face cards (menu w) i=face cards echo (3*j) := by
  let i := n w+3*(j+cycleLength*r)
  have b : 3*cycleLength=Nine.fixed.period := by
    have := Nine.fixed.aligned
    unfold cycleLength
    omega
  have q : i=3*j+Nine.fixed.period*(w.length+r) := by
    rw [Nat.mul_add _ w.length,←b]
    unfold i n
    rw [Nat.mul_add 3 j,←Nat.mul_assoc 3 cycleLength,←b]
    omega
  have d := align w
  have a (k : Nat) : cards (i+k)=cards (3*j+k) := by
    rw [q,show 3*j+Nine.fixed.period*(w.length+r)+k=
      3*j+k+Nine.fixed.period*(w.length+r) by omega,controlAgain]
  have e (k : Nat) : menu w ((i+k)/3)=echo ((3*j+k)/3) := by
    have z : (i+k)/3=(3*j+k)/3+Nine.fixed.period/3*(w.length+r) := by
      have x := congrArg (fun y => y*(w.length+r)) b
      simp only [Nat.mul_assoc,cycleLength] at x
      omega
    rw [menu,if_neg (by unfold i;omega),z,repeats]
  have p : i%3=3*j%3 := by unfold i;omega
  refine ⟨sameSupply p a e,?_⟩
  have c := a 0
  have m := e 0
  simp only [Nat.add_zero] at c m
  change face cards (menu w) i=_
  rw [face,face,openGroup,openGroup,fresh,fresh,p,m,c]

theorem wireAt (w : List Token) (j : Nat) :
    wire (menu w) (board w) (n w+j)=readout w (j/3) := by
  have a := triple w (j/3) (j%3) (by omega)
  rw [Nat.div_add_mod,restart,←run_add,←Nat.mul_add,(loaded w).data] at a
  rw [wire,current,a]
  rw [readout,restart,←run_add]

theorem queued (w : List Token) (j r : Nat) :
    Ready (frame w (j+cycleLength*r)) cards echo (3*j)
      (before w (j+cycleLength*r),readout w (j+cycleLength*r)) := by
  let k := j+cycleLength*r
  have t := (loaded w).live (n w+3*k)
  have g := faceAgain w j r
  rw [Ready,pair,wireAt,show 3*k/3=k by omega,g.1,g.2] at t
  rw [Ready,frame,restart,←run_add,show length*n w+417222*(j+cycleLength*r)=length*(n w+3*k)
      by unfold k length;omega]
  exact t

theorem idle {w : List Token} {j m : Nat} (zero : ∀i,i<m → readout w (j+i)=false)
    (r k : Nat) (l : cycleLength*r+k<m) :
    Ready (frame w (j+cycleLength*r+k)) cards echo (3*(j+k)) (before w j,false) := by
  rw [show j+cycleLength*r+k=j+k+cycleLength*r by omega]
  have t := queued w (j+k) r
  have f := unchanged (control cards) (receive cards (menu w) (board w))
    (n w+3*j) (3*(cycleLength*r+k)) (by
      intro i z
      rw [receive,Nat.add_assoc,wireAt,show (3*j+i)/3=j+i/3 by omega,zero _ (by omega),
        Bool.and_false])
  have a : before w (j+k+cycleLength*r)=before w j := by
    rw [before,before,show n w+3*(j+k+cycleLength*r)=n w+3*j+3*(cycleLength*r+k) by omega,f]
  have b : readout w (j+k+cycleLength*r)=false := by
    rw [show j+k+cycleLength*r=j+(cycleLength*r+k) by omega,zero _ l]
  rwa [a,b] at t

end Rule30.Penta.Toll.Swift.Hold.Boot.Short
