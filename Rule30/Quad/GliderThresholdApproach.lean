import Rule30.Quad.GliderThresholdFinal

/-! The last approach is through identical idle cards. Far enough
ahead of the pulse only a waiting card is visible. Four cards close
to the crossing require checks of the active front. -/
namespace Rule30.Quad.Glider.Threshold
open Ruler Packet Plan.Packed
open Tally (Machine rest Stream)

structure Stage (x : Row) (t : Nat) (j : Int) (s : Stream) : Prop where
  state : Machine (frame x t) j false s
  current : s 0=idle

def wing (d n : Nat) := join 1 24 ((Tally.tile idle d) >>> 2500) (lane d n).raw

variable {x : Row} {j : Int} {s : Stream} {t u d n r : Nat}

theorem Stage.pass (a : Stage x t j s) :
    Tally.Done (frame x t) (j-2524) 1932 false (rest s 1) := by
  have z := a.state.step
  rw [a.current] at z
  exact z

theorem Stage.next (a : Stage x t j s) :
    Machine (frame x (t+1932)) (j-2524) false (rest s 1) := by
  rw [add]
  exact a.pass.ready

theorem Stage.launch (a : Stage x t j s) : At x t (j-2524) 0 2562 := by
  have p := a.state.bank.first
  rw [a.current] at p
  have m : Tally.Mark (frame x t) (j-2524+2524) false := by
    rw [Int.sub_add_cancel];exact a.state.mark
  exact Has.append p m

theorem Stage.mid (a : Stage x t j s) : At x t (j-2524) 650 1709 :=
  (a.launch.more (e:=112) (m:=2410) Tally.start2Pass (by decide)).more Tally.first2Pass (by decide)

theorem Stage.fresh (a : Stage x t j s) (e : d≤1932) :
    Tally.Bank (frame x (t+d)) (j-2524) d (rest s 1) := by
  rw [add]
  exact a.pass.atPhase a.state.bank.tail d e

theorem Stage.extend (a : Stage x t j s) (b : s 1=idle) (e : d≤1932)
    (z : At x t (j-2524) d n) :
    Has (frame x (t+d)) (j-2548) (24+n) (wing d n) := by
  have p := a.fresh e 0
  rw [rest,Nat.add_zero,b] at p
  have g : Has (frame x (t+d)) (j-2548) 24 (Tally.tile idle d >>> 2500) := by
    intro i hi
    rw [Nat.testBit_shiftRight,p _ (by omega)]
    congr 1
    unfold Tally.slot;omega
  exact g.append (by rw [show j-2548+↑(24:Nat)=j-2524 by omega];exact z)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private theorem four : rejects (24+2562) (wing 0 2562) 204 193=true := by decide +kernel
private theorem three : rejects (24+2562) (wing 0 2562) 796 785=true := by decide +kernel
private theorem twoA : rejects (24+2562) (wing 0 2562) 1388 650=true := by decide +kernel
private theorem twoB : rejects (24+1709) (wing 650 1709) 738 727=true := by decide +kernel

theorem Stage.quiet (a : Stage x t j s) (pos : 0<r) (b : 1<r → s 1=idle)
    (loc : j+↑t=592*↑r-78) (lo : t≤u) (hi : u<t+1932) : ¬signal x u := by
  by_cases far : -54-↑u+12<j-2524
  · have z := a.fresh (d:=u-t) (by omega)
    rw [Nat.add_sub_of_le lo] at z
    exact waiting z far
  by_cases endNow : r=1
  · exact finalCard a.launch (by omega) (active a.next.mark (by omega)) lo hi
  have z := a.extend (b (by omega)) (by decide) a.launch
  have g : r=2 ∨ r=3 ∨ r=4 := by omega
  rcases g with h|h|h
  · by_cases e : u<t+650
    · exact cone z (by omega) twoA (by omega) (by omega)
    exact cone (a.extend (b (by omega)) (by decide) a.mid) (by omega) twoB (by omega) (by omega)
  · exact cone z (by omega) three (by omega) (by omega)
  exact cone z (by omega) four (by omega) (by omega)

theorem through (m : Machine (frame x t) j false s) (b : ∀ i<r,s i=idle)
    (loc : j+↑t=592*↑r-78) :
    signal x (t+1932*r) ∧ ∀ u,t≤u → u<t+1932*r → ¬signal x u := by
  induction r generalizing s t j with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact ⟨active m.mark (by omega),fun _ _ _ => by omega⟩
  | succ r ih =>
    have a : Stage x t j s := ⟨m,b 0 (by omega)⟩
    have z := ih a.next (fun i hi => b (1+i) (by omega)) (by omega)
    rw [show t+1932*(r+1)=t+1932+1932*r by omega]
    refine ⟨z.1,?_⟩
    intro u lo hi
    by_cases e : u<t+1932
    · exact a.quiet (r:=r+1) (by omega) (fun _ => b 1 (by omega)) loc lo e
    exact z.2 u (by omega) hi

end Rule30.Quad.Glider.Threshold
