import Rule30.FrontGate

/-!
Both gates write their exact answer into raw cells at the same
unbounded sequence of coordinates. Every such cell saw only the
uncut background at every earlier tick in its moving frame.
-/
namespace Rule30.Rotor.Front.Gate
open Ruler

def date (n : Nat) := 1941+390*n

def Hit (m x y : Bool) (n : Nat) :=
  let w := seed m x y
  frame w (date n) (receiver n)=result m x y ∧
    frame ground (9+date n) (receiver n)=false ∧
    ∀ t<date n, ∀ j≤receiver n, frame w t j=frame ground (9+t) j

set_option maxRecDepth 25000
set_option maxHeartbeats 16000000

private theorem early (m x y : Bool) :
    safe 2297 (data m x y) (evolve pairStock 9) 1941=true := by
  cases m <;> cases x <;> cases y <;> decide +kernel

theorem initial (m x y : Bool) {t : Nat} (e : t<1941) (j : Int) (l : j≤ -2454) :
    frame (seed m x y) t j=frame ground (9+t) j := by
  by_cases low : j< -4750
  · rw [add ground]
    exact light_cone (fun i _ q => (tails m x y i).1 (by omega))
  let i := (j+4750).toNat
  have q := (earlier (early m x y) t e).read i (by unfold i;omega)
  rw [← evolve_add,← ground_read _ (by omega) _ (by unfold i;omega),
    ← (packed_input _ _ _).after _ _,show -4750+↑i=j by unfold i;omega] at q
  exact q

/-- The entire left half-line is still at stock when the new
cell is reached, except for the target if the answer is one. -/
theorem hit (m x y : Bool) (n : Nat) : Hit m x y n := by
  let w := seed m x y
  let a := offset (result m x y)
  let v := shift (frame w 1941) a
  have h : Live v := launch _ _ _
  have test (s k : Nat) (l : k<390) (j : Int) (lo : j< -4750+↑(line k)) :
      frame w (1941+(390*s+k)) (j-486*s+a)=frame base k j := by
    have q := h.corridor s l lo
    rw [show v=shift (frame w 1941) a by rfl,move,shift,← add] at q
    exact q
  have low : 0≤a := by unfold a offset;split <;> decide
  have b : frame ground (9+date n) (receiver n)=false := by
    rw [date,← Nat.add_assoc,show 9+1941=1950 by rfl]
    simpa only [checkAt,offset,if_true,Int.add_zero] using background_off n true
  refine ⟨?_,b,?_⟩
  · have next := test n 0 (by decide) (-2454-a) (by unfold line;omega)
    rw [show -2454-a-486*↑n+a=receiver n by unfold receiver;omega,origin,Nat.add_zero] at next
    rw [date,next]
    unfold a
    cases q : result m x y
    · have eq := (boundary (r:=0) (by decide)).2 (-2454-19) (by rw [anchor];decide)
      rw [origin,Nat.add_zero] at eq
      change base (-2454-19)=false
      rw [eq,← phase19 _ (-2454-19),show (-2454:Int)-19+19= -2454 by decide]
      exact one.2
    exact one.1
  intro t lt j le
  by_cases before : t<1941
  · exact initial _ _ _ before _ (by unfold receiver at le;omega)
  let s := (t-1941)/390
  let k := (t-1941)%390
  have l : k<390 := by unfold k;omega
  have early : s<n := by unfold date at lt;unfold s;omega
  let i := j+486*s-a
  have z : i< -↑(depth k) := by
    have := (band l).2.2
    unfold receiver at le;unfold i;omega
  have g : i< -4750+↑(line k) := by
    have := (band l).1
    unfold line;omega
  have u := test s k l i g
  have f := background (result m x y) s k i
  have r : t=1941+(390*s+k) := by unfold s k;omega
  have p : i-486*s+a=j := by unfold i;omega
  rw [← r,p] at u
  change frame ground (Front.date s k) (i-486*s+a)=_ at f
  rw [p,show Front.date s k=9+t by unfold Front.date;omega] at f
  exact u.trans (((boundary l).2 i z).trans f.symm)

/-- Two literal Boolean inputs and a literal NAND at all
sites −513−96*n on the ordinary physical row. -/
theorem nand (x y : Bool) (n : Nat) :
    run (seed true x y) (1941+390*n) (-513-96*(n:Int))=(!(x && y)) := by
  have e := (hit true x y n).1
  rw [frame,date,show receiver n+↑(1941+390*n:Nat)= -513-96*(n:Int) by unfold receiver;omega] at e
  exact e

theorem implication (x y : Bool) (n : Nat) :
    run (seed false x y) (1941+390*n) (-513-96*(n:Int))=(x || !y) := by
  have e := (hit false x y n).1
  rw [frame,date,show receiver n+↑(1941+390*n:Nat)= -513-96*(n:Int) by unfold receiver;omega] at e
  exact e

end Rule30.Rotor.Front.Gate
