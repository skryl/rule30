import Rule30.WatchHeadEquityPair

/-!
A diagnostic change of the zero flag two ticks into a positive
visit selects the other physical address. Both sites still return
to zero at tick 21. No such change is made in the ordinary orbit.
-/
namespace Rule30.HeadEquity
open Ruler (frame add same)
open Quad.Glider
open Quad.Glider.Tally (Pending Stream)
open Packet (Has agree evolve)
open Plan.Packed (join)

variable {x : Row} {j : Int} {n : Nat} {u v : Bool} {w : Stream}

private def cap : Nat := 0x3380c486aa

private theorem cover (h : Has x j 38 cap) :
    Table.Stable x j 46 18 := by
  have ok : ∀ k : Fin 18, agree 2 (evolve cap k.val) (Table.line (46+k.val))=true := by
    decide +kernel
  intro i hi
  exact after h i (m:=2) (by omega) |>.replace (Nat.le_refl _) (ok ⟨i,hi⟩)

private theorem prefixBits (h : Pending x j (n+1) w) (a : w 0=.probe u v) :
    Has (Tally.redirect x j) (j-19) 19 0x76ab4 := by
  have b := h.wait (t:=2) (by omega) 0
  rw [a,show Tally.slot j 0=j-2524 by unfold Tally.slot;omega] at b
  have f : Has (frame x 2) (j-19) 19 0x66ab4 := by
    refine Has.replace (a:=Tally.tile (.probe u v) 2>>>2505) ?_ (Nat.le_refl _)
      (by cases u <;> cases v <;> decide +kernel)
    intro i hi
    rw [Nat.testBit_shiftRight,b (2505+i) (by omega)]
    congr 1;omega
  have z := Tally.flipped f 16
  rw [show j-19+↑(16:Nat)=j-3 by omega,Tally.flip,(h.zero a).1,show (n+1==0)=false by simp] at z
  exact z

private theorem changed (h : Pending x j (n+1) w) (a : w 0=.probe u v) :
    Has (frame (Tally.redirect x j) 18) (j-19) 13 0xc := by
  let z := Tally.redirect x j
  let y : Row := fun i => if i<j then z i else cap.testBit (i-j).toNat
  have f : Has y j 38 cap := by
    intro i hi
    simp [y,show ¬j+↑i<j by omega,show (j+↑i-j).toNat=i by omega]
  have o : Courier.Below z y j := by intro i hi;simp [y,hi]
  have g : Table.Stable z j 46 18 := by
    have e (i : Int) (hi : j≤i) : z i=frame x 2 i := by
      rw [show z=Tally.redirect x j from rfl,Tally.redirect,Courier.set,if_neg (by omega)]
    intro i hi k hk
    rw [same e i _ (by omega),←add,show 46+i=44+(2+i) by omega]
    exact h.quiet _ (by omega) _ hk
  have p : Has y (j-19) 19 0x76ab4 := by
    intro i hi
    rw [←o _ (by omega)]
    exact prefixBits h a i hi
  have q : Has y (j-19+↑(19:Nat)) 38 cap := by rw [show j-19+↑(19:Nat)=j by omega];exact f
  have r : Has (frame y 18) (j-19) 13 0xc :=
    (after (p.append q) 18 (m:=13) (by decide)).replace (Nat.le_refl _) (by decide +kernel)
  intro i hi
  exact (r i hi).trans ((g.equal (cover f) o) _ (by omega)).symm

theorem redirectedPair (h : Pending x j (n+1) w) (a : w 0=.probe u v) :
    PairWrite (frame (Tally.redirect x j) 18) j true := by
  have f := changed h a
  have g := after f 1 (m:=11) (by decide)
  constructor
  · rw [show j-17=j-19+↑(2:Nat) by omega,←f 2 (by decide)]
    rfl
  · rw [show j-9=j-19+↑(10:Nat) by omega,←f 10 (by decide)]
    rfl
  rw [show j-17=j-19+↑(2:Nat) by omega,show j-9=j-19+↑(10:Nat) by omega,
    ←g 2 (by decide),←g 10 (by decide)]
  decide

end Rule30.HeadEquity
