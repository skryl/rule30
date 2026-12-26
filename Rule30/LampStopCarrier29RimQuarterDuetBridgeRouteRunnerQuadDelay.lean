import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadReceivers

/-! The positive paths also give first local alarms.
Their actual launch coordinates shift by 29 times the two-bit sum.
No first-hit statement on a different site follows from this alone. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 3500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Quad
open Rearm (Machine West)
variable {x : Row} {s : RingScan.Tape} {v : Plan} {n k t r i d j : Nat} {b : Bool}

theorem transitWide (h : Machine x n k (cell b s)) (f : ∀r,Safe 0 s r)
    (l : 66≤k) (g : 3828≤d) : Clean x n d 7333 :=
  fun _ e => shield (SafeAll f b) h.space h.west h.live.prior _ _ (by omega)

theorem chargedWide (h : Machine x n (266*(k+1)) (feed v i)) (e : 3828≤d) :
    Clean x n d 29332 := by
  rw [unfoldFeed] at h
  have f := safe v (i+1)
  have g := SafeAll f (!(v i).2)
  have a := SafeAll g (!(v i).1)
  have y := SafeAll a (v i).2
  have b := debitCell h (y 0).fixed (by omega)
  have c := debitCell b (a 0).fixed (by omega)
  have u := debitCell c (g 0).fixed (by omega)
  have p := transitWide h y (by omega) e
  have q := transitWide b a (by omega) e
  have r := transitWide c g (by omega) e
  have z := transitWide u f (by cases (v i).1 <;> simp <;> omega) e
  exact p.add (q.add (r.add z rfl) rfl) rfl

theorem savedWide (h : Machine x n (266*k) (feed v i)) (e : 3828≤d)
    (a : Clean (frame x (29332*k)) (n+29332*k) d t) : Clean x n d (29332*k+t) := by
  induction k generalizing x n i with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,Ruler.origin] at a
    simpa using a
  | succ k ih =>
    rw [show 29332*(k+1)=29332+29332*k by omega,Ruler.add,←Nat.add_assoc n] at a
    rw [show 29332*(k+1)+t=29332+(29332*k+t) by omega]
    exact (chargedWide h e).add (ih (debit h) a) rfl


def delay (v : Plan) (i : Nat) := 29*((v i).1.toNat+(v i).2.toNat)

theorem bound (v : Plan) (i : Nat) : delay v i≤58 := by
  unfold delay
  cases (v i).1 <;> cases (v i).2 <;> decide

theorem timely (h : Machine x n 0 (feed v i)) :
    Clean x n (3886-delay v i) (11799+delay v i) ∧
    Tile.Mark.present (frame x (11799+delay v i)) (n+16158) := by
  have m := (added h).2.2.2
  have b := Balance.alarm (b:=!(v i).1) (c:=!(v i).2) (s:=feed v (i+1)) m
  rw [←Ruler.add,←Nat.add_assoc,Nat.add_assoc n] at b
  refine ⟨?_,b⟩
  rw [unfoldFeed] at h
  have g := SafeAll (safe v (i+1)) (!(v i).2)
  have u := SafeAll g (!(v i).1)
  have y := SafeAll u (v i).2
  have p := shot h y
  have q := shot p u
  have z : Clean (frame (frame x (age (v i).1)) (age (v i).2)) (n+7333+7333) 0 1019 :=
    fun _ l => Balance.quiet q l
  have a := (pass p u 0).add z (by rw [Nat.add_zero,total,Nat.add_zero])
  have r := (pass h y (lag (v i).2+0)).add a (by rw [←Nat.add_assoc,total])
  rw [show lag (v i).1+(lag (v i).2+0)=3886-delay v i by
        unfold delay;cases (v i).1 <;> cases (v i).2 <;> decide,
      show age (v i).1+(age (v i).2+1019)=11799+delay v i by
        unfold delay;cases (v i).1 <;> cases (v i).2 <;> decide] at r
  exact r

theorem advance (h : Machine x n 0 (feed v i)) (j : Nat) :
    Clean x n (3886-delay v (i+j)+7714*j) (21618*j+(11799+delay v (i+j))) ∧
    Tile.Mark.present (frame x (21618*j+(11799+delay v (i+j)))) (n+29332*j+16158) := by
  induction j generalizing x n i with
  | zero => simpa [Nat.mul_zero] using timely h
  | succ j ih =>
    have y := again h 1
    rw [Nat.mul_one,Nat.mul_one] at y
    obtain ⟨f,g⟩ := ih y
    have z := (crossing h (3886-delay v (i+1+j)+7714*j)).add f (by omega)
    rw [←Ruler.add] at g
    rw [show i+(j+1)=i+1+j by omega,
        show 3886-delay v (i+1+j)+7714*(j+1)=7714+(3886-delay v (i+1+j)+7714*j) by omega,
        show 21618*(j+1)+(11799+delay v (i+1+j))=21618+(21618*j+(11799+delay v (i+1+j))) by omega,
        show n+29332*(j+1)=n+29332+29332*j by omega]
    exact ⟨z,g⟩

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
