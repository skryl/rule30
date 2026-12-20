import Rule30.HiddenFollowSite

/-!
Causal tests on copies of the computed-address orbit. Reversing the
generated AND at either tick 39 or tick 50 selects the opposite entry,
including on the all-time physical detector. The intact contacts and
alarm are proved separately in HiddenFollowCompute and HiddenFollowSite.
-/
namespace Rule30.HiddenFollow.Computed
open HiddenTile HiddenTile.Relay
open HiddenTile.Turn (port)
open Ruler (frame)
open Register (detector)

def flipped (p t r : Nat) := play p t ^^^ (2^r)

theorem trials : ∀ x y b c,
    let p := pack true x y b c
    let v := flipped p 39 66
    let w := flipped p 50 51
    check 52 v 39=true ∧ check 41 w 50=true ∧
    (play v 11).testBit 51=(!(x && y)) ∧
    (play v 52).testBit 0=select (!(x && y)) b c ∧
    (play w 41).testBit 0=select (!(x && y)) b c := by decide +kernel

variable {n t r : Nat} {z : Row} {x y b c : Bool}

def trial (z : Row) (n t r : Nat) := flip (run z t) (start n+↑r+↑t)

theorem trialWord (h : Live z n true x y b c) (t r : Nat) :
    Strip (trial z n t r) (start n+↑t) (239-2*t) (flipped (pack true x y b c) t r) := by
  intro i l
  rw [flipped,Nat.testBit_xor,Nat.testBit_two_pow,trial,flip,put]
  have a := evolve h.1 t i l
  rw [frame] at a
  by_cases g : r=i
  · subst r
    rw [if_pos (by omega),a,decide_eq_true rfl,Bool.xor_true]
  rw [if_neg (by omega),show start n+↑t+↑i=start n+↑i+↑t by omega,a,
    decide_eq_false g,Bool.xor_false]

theorem copied (h : Live z n true x y b c) {t r : Nat}
    (s : t≤91) (u : check (91-t) (flipped (pack true x y b c) t r) t=true)
    (k : Nat) (l : k≤91-t) (i : Int) (p : i<start n+↑t) :
    frame (trial z n t r) k i=frame (run z t) k i := by
  induction k generalizing i with
  | zero =>
    rw [Ruler.origin,Ruler.origin,trial,flip,put,if_neg (by omega)]
  | succ k ih =>
    have common (a : Int) (e : a<start n+↑t+2) :
        frame (trial z n t r) k a=frame (run z t) k a := by
      by_cases d : a<start n+↑t
      · exact ih (by omega) _ d
      let j := (a-(start n+↑t)).toNat
      have g : j<2 := by unfold j;omega
      have b₁ := ((evolve (trialWord h t r) k).trim (m:=2) (by omega)
        (sound u k (by omega))) j g
      have b₂ := h.1.pair (t+k) (by omega) j g
      rw [show start n+↑t+↑j=a by unfold j;omega] at b₁
      rw [frame,run_add,show start n+↑j+↑(t+k)=a+↑k by unfold j;omega] at b₂
      exact b₁.trans b₂.symm
    rw [advance,advance,common _ (by omega),common _ (by omega),common _ (by omega)]

theorem reportTrial (h : Live z n true x y b c) (m : 180≤n) (s : t≤91)
    (u : check (91-t) (flipped (pack true x y b c) t r) t=true)
    (o : (play (flipped (pack true x y b c) t r) (91-t)).testBit 0=
      select (!(x && y)) b c) (k : Nat) :
    detector.fires (run (trial z n t r) k) ↔
      t+k=68*n+171 ∧ select (!(x && y)) b c=true := by
  have l : ∀ i<port n,run (trial z n t r) (91-t) i=Turn.dock n i := by
    intro i a
    have e := copied h s u (91-t) (by omega) (i-↑(91-t:Nat)) (by unfold start;omega)
    rwa [frame,frame,Int.sub_add_cancel,←run_add,show t+(91-t)=91 by omega,h.dock _ a] at e
  have v := ((evolve (trialWord h t r) (91-t)) 0 (by omega)).trans o
  rw [frame,show start n+↑t+↑(0:Nat)+↑(91-t:Nat)=port n by unfold start;omega] at v
  have w := Turn.docked l
  rw [v] at w
  have g := Turn.alarm (d:=91-t) (x:=trial z n t r) (by rw [run_add];exact w)
    (by omega : 11*(91-t+69)+40≤10*n) k
  rw [g]
  exact and_congr_left (fun _ => by unfold Turn.report Buffer.endTime Buffer.spanTime;omega)

theorem reverse (h : Live z n true x y b c) (m : 180≤n) :
    let v := flip (run z 39) (start n+105)
    let w := flip (run z 50) (start n+101)
    run v 11 (start n+101)=(!run z 50 (start n+101)) ∧
    (∀ k, detector.fires (run v k) ↔ 39+k=68*n+171 ∧ select (!(x && y)) b c=true) ∧
    (∀ k, detector.fires (run w k) ↔ 50+k=68*n+171 ∧ select (!(x && y)) b c=true) := by
  obtain ⟨u,f,a,o,p⟩ := trials x y b c
  have r := ((evolve (trialWord h 39 66) 11) 51 (by decide)).trans a
  rw [frame,show start n+↑(39:Nat)+↑(51:Nat)+↑(11:Nat)=start n+101 by omega] at r
  have e := reportTrial (t:=39) (r:=66) h m (by decide) u o
  have g := reportTrial (t:=50) (r:=51) h m (by decide) f p
  rw [trial,show start n+↑(66:Nat)+↑(39:Nat)=start n+105 by omega] at r e
  rw [trial,show start n+↑(51:Nat)+↑(50:Nat)=start n+101 by omega] at g
  dsimp only
  rw [h.1.history.2.2.2.2.2.1,Bool.true_and]
  exact ⟨r,e,g⟩

end Rule30.HiddenFollow.Computed
