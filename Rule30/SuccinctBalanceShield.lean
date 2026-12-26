import Rule30.SuccinctBalanceRace

/-! Protect all three receivers together as the first two charges
are generated. The last cut follows all six writes, so the bound
also covers a receiver 58 sites to the east of the actual signal.
Neither receiver choices nor hit times are inputs to the orbit. -/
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
attribute [local irreducible] Rule30.run
variable {x : Row} {s : RingScan.Tape} {v : Plan} {n i j t d u : Nat} {b : Bool}

theorem outer (h : Machine x n 0 (cell b s)) (f : ∀r,Safe 0 s r)
    (u : 1885≤d) : Clean x n d (age b) := by
  intro t l
  have a : age b≤5419 := by cases b <;> decide
  by_cases z : t≤2358
  · exact shield (SafeAll f b) h.space h.west h.live.prior _ _ (by omega)
  by_cases y : t≤3211
  · exact protectedCut h f [] (direct b true) rfl (by rw [ticks];omega)
      (by rw [ticks,rays];omega)
  by_cases c : t≤3977
  · exact protectedCut h f [.write true,.write b]
      [.write true,.write true,.write true,.write true,.charge] rfl
      (by simp [ticks,Op.base];omega) (by simp [ticks,rays,Op.base,Op.span];omega)
  by_cases e : t≤4743
  · exact protectedCut h f (lead b true) [.write true,.write true,.charge] rfl
      (by simp [lead,ticks,Op.base];omega) (by simp [lead,ticks,rays,Op.base,Op.span];omega)
  by_cases g : t≤5126
  · exact protectedCut h f (next b true) [.write true,.charge] rfl
      (by simp [next,lead,ticks,Op.base];omega)
      (by simp [next,lead,ticks,rays,Op.base,Op.span];omega)
  exact protectedCut h f (next b true ++ [.write true]) [.charge] rfl
    (by simp [next,lead,ticks,Op.base];omega)
    (by simp [next,lead,ticks,rays,Op.base,Op.span];omega)

theorem past (h : Machine x n 0 (feed v i)) (l : u≤58) :
    Clean x n (3886-u) (10780+delay v i) := by
  rw [unfoldFeed] at h
  have f := SafeAll (safe v (i+1)) (!(v i).2)
  have a := SafeAll f (!(v i).1)
  have y := SafeAll a (v i).2
  have p := shot h y
  have d : lag (v i).1≤1943 := by unfold lag;omega
  have e := total (v i).1
  have q := outer p a (d:=3886-u-lag (v i).1) (by omega)
  have g := (outer h y (d:=3886-u) (by omega)).add q (by omega)
  rw [show age (v i).1+age (v i).2=10780+delay v i by unfold age delay;omega] at g
  exact g

theorem allPast (h : Machine x n 0 (feed v i)) (j : Nat) (l : u≤58) :
    Clean x n (3886-u+7714*j) (21618*j+(10780+delay v (i+j))) := by
  induction j generalizing x n i with
  | zero => simpa using past h l
  | succ j ih =>
    have y := again h 1
    rw [Nat.mul_one,Nat.mul_one] at y
    have z := (crossing h (3886-u+7714*j)).add (ih y) (by omega)
    rw [show i+(j+1)=i+1+j by omega,
        show 3886-u+7714*(j+1)=7714+(3886-u+7714*j) by omega,
        show 21618*(j+1)+(10780+delay v (i+1+j))=
          21618+(21618*j+(10780+delay v (i+1+j))) by omega]
    exact z

theorem silentUntil {w : List Bool} (h : Tile.first (row v w b) t) (j : Nat) (l : u≤58)
    {r : Nat} (a : r<moment v w t j) : ¬sensor (run (row v w b) r) j u := by
  obtain ⟨rfl,rfl⟩ := (exactly v w b t).mp h
  have y := allPast (reached v w) j l
  rw [ray] at y
  rw [position _ _ _ l]
  by_cases c : r<6
  · exact shield (fun r => (safe v 0 r).pre (p:=23) (k:=6) (by decide)) (by decide)
      (boundary _ _ _) (arrival v w).prior _ _ (by omega)
  have q := savedWide (launch v w) (d:=3886-u+7714*j) (by omega)
    (t:=21618*j+(10780+delay v (count w+j))) (by rw [←Ruler.add];exact y)
    (r-6) (by unfold moment whenZero at a;omega)
  rw [←Ruler.add,show 6+(r-6)=r by omega,
    show 2+(473+(3886-u+7714*j)+(r-6))=r+4355+7714*j-u by omega] at q
  exact q

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
