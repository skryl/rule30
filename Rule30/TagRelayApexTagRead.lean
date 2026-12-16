import Rule30.TagRelayApexTagScreen
import Rule30.TagRelayApexTagRun

/-! Fourteen single-cell readings at fixed times relative to a visit.
Data slot two (zero-based) is active low. All other readings are
active high. Empty slots have a decoded data bit of zero. -/
namespace Rule30.TagRelay.Apex.Tag
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Rule30.Packet (Has evolve)
open Ivy.Fifo (Word)
open Fir (view)
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 160000000

namespace Screen

/-- Time since the launch pulse and spatial offset in its moving frame. -/
def tap (occupied : Bool) (j : Fin 7) : Nat × Nat :=
  if occupied then
    [(34,3032),(434,2581),(230,2839),(416,2734),(101,2981),(232,2838),(640,2316)][j.val]!
  else
    [(605,2485),(272,2797),(49,3057),(99,2979),(248,2816),(232,2838),(640,2316)][j.val]!

def time (b : Bool) (j : Fin 7) := 662+(tap b j).1
def site (b : Bool) (j : Fin 7) : Int := -645+(-3064+↑(tap b j).1+↑(tap b j).2)
def decode (b : Bool) (j : Fin 7) (v : Bool) := if !b && j==2 then !v else v
def value (w : Word) (b : Bool) (j : Fin 7) :=
  if b then decide (j.val<w.length) else w[j.val]?.getD false

theorem readings (i : Nibble) (b : Bool) (j : Fin 7) :
    decode b j ((evolve (packed i) (tap b j).1).testBit (tap b j).2)=value (tape i) b j := by
  decide +revert +kernel

theorem within (b : Bool) (j : Fin 7) :
    (tap b j).2+2*(tap b j).1<3464 ∨
    ((tap b j).1=416 ∧ (tap b j).2<2735) ∨
    (605≤(tap b j).1 ∧ (tap b j).2+2*((tap b j).1-605)<2486) := by decide +revert +kernel

private theorem more (v m n : Nat) : evolve (evolve v m) n=evolve v (m+n) := by
  induction m generalizing v with
  | zero => rw [Nat.zero_add,evolve]
  | succ m ih => rw [evolve,ih,Nat.succ_add,evolve]

variable {x : Row} {i : Nibble}

theorem observed (h : Has x (-3064) 3464 (packed i)) (b : Bool) (j : Fin 7) :
    run x (tap b j).1 (-3064+↑(tap b j).1+↑(tap b j).2)=
      (evolve (packed i) (tap b j).1).testBit (tap b j).2 := by
  have e := within b j
  generalize tap b j=p at *
  obtain ⟨t,k⟩ := p
  dsimp only at *
  rcases e with l|⟨rfl,l⟩|⟨r,l⟩
  · exact (h.after (m:=k+1) t (by omega) k (by omega)).symm
  · exact ((covered i).1.sound h k l).symm
  have a := ((covered i).2.sound h).after (m:=k+1) (t-605) (by omega)
  rw [←run_add,more,show 605+(t-605)=t by omega,
    show (-3064+(605:Nat)+(↑(t-605):Int))= -3064+↑t by omega] at a
  exact (a _ (by omega)).symm

theorem pulse (g : Corridor x (distance spins) i) : Has x (-3064) 3464 (packed i) := by
  have a : Has x (-3064) 3064 preamble := by
    intro j l
    have h : plan.rail (distance spins)-2= -13861 := rfl
    rw [g.2.1 _ (by omega) (by omega)]
    exact low ⟨j,l⟩
  refine a.append (m:=400) (b:=shot i) ?_
  rw [←samePulse]
  intro k l
  simpa using (g.2.2 k l).symm

/-- All slots are read from the same trajectory, independently of
the cursor and without a prior label measurement. -/
theorem read (g : Prepared x i) (n : Nat) (b : Bool) (j : Fin 7) :
    decode b j (run x (visit*n+time b j) (site b j))=value (reaches i n) b j := by
  have v : Corridor (start (run x (visit*n))) (distance spins) (position i n) :=
    routed (y:=(step n).west (carry spins (Stream.tape program (n+1)))) (r:=reader)
      (ready g n) (far spins)
  have h := observed (pulse v) b j
  rw [start,Fir.view_run,view,←run_add,←run_add] at h
  rw [←(correct i n).2,←readings]
  exact congrArg (decode b j) h

theorem data (g : Prepared x i) (n : Nat) (j : Fin 7) :
    decode false j (run x (visit*n+time false j) (site false j))=
      (reaches i n)[j.val]?.getD false := read g n false j

theorem occupied (g : Prepared x i) (n : Nat) (j : Fin 7) :
    run x (visit*n+time true j) (site true j)=decide (j.val<(reaches i n).length) :=
  read g n true j

theorem head (g : Prepared x i) (n : Nat) :
    run x (visit*n+1267) (-619)=(reaches i n).head?.getD false := by
  have a := data g n 0
  rw [show time false 0=1267 by decide,show site false 0= -619 by decide,decode] at a
  simp only [Bool.not_false,Bool.true_and,show ((0:Fin 7)==2)=false by decide,Bool.false_eq_true, ↓reduceIte] at a
  rw [List.head?_eq_getElem?]
  exact a

end Screen

end Rule30.TagRelay.Apex.Tag
