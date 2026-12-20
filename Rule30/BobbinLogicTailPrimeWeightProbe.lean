import Rule30.BobbinLogicTailPrimeWeight

/-! The read instruction exposes a zero test before restoring the register. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 2048


namespace Weight
variable {x s : Tape} {n i : Nat} {a : Fin 5}

private def watch : List Tile := [2,1,2,3,1,2,0,4]
private def markers : Fin 5 → Trace
  | 0 => digits "1222"
  | 1 => digits "1222"
  | 2 => digits "2002020012120"
  | 3 => digits "1222"
  | _ => digits "2002122000212212002122121"

private def base : Fin 5 → Nat
  | 0 => 16
  | 1 => 16
  | 2 => 15
  | 3 => 16
  | _ => 14

private def routewatch0 : List Hop := [
    ⟨2,[(14,digits "22120121220122120000")],digits "2002020021"⟩,
    ⟨1,[],digits "20020200121"⟩,
    ⟨2,[(14,digits "2212012122012202121222")],digits "200122012201"⟩,
    ⟨3,[(14,digits "22120121220122120000121"), (14,digits "1212120202001212120202001212012121")],digits "20012120200"⟩,
    ⟨1,[],digits "2002122120020"⟩,
    ⟨2,[(14,digits "22120121220122120021222")],digits "2002020002"⟩,
    ⟨1,[],digits "202121220"⟩,
    ⟨4,[(14,digits "22120121220122221200"), (14,digits "121212020200121212020200121201"), (14,digits "012201221200012201221200012201221200012120")],digits "1222"⟩]

private theorem goodwatch0 :
    valid (digits "1222") (pattern 0) watch routewatch0=true := by
  decide +kernel

private def routewatch1 : List Hop := [
    ⟨2,[(14,digits "22120121220122120021221")],digits "200202000"⟩,
    ⟨1,[],digits "200202000"⟩,
    ⟨2,[(14,digits "22120121220122021201")],digits "200122012201"⟩,
    ⟨3,[(14,digits "22120121220122120000121"), (14,digits "1212120202001212120202001212012121")],digits "20012120200"⟩,
    ⟨1,[],digits "2002122120020"⟩,
    ⟨2,[(14,digits "22120121220122120021222")],digits "2002020002"⟩,
    ⟨1,[],digits "202121220"⟩,
    ⟨4,[(14,digits "22120121220122221200"), (14,digits "121212020200121212020200121201"), (14,digits "012201221200012201221200012201221200012120")],digits "1222"⟩]

private theorem goodwatch1 :
    valid (digits "1222") (pattern 1) watch routewatch1=true := by
  decide +kernel

private def routewatch2 : List Hop := [
    ⟨2,[(14,digits "22120121220121")],digits "1222"⟩,
    ⟨1,[],digits "1222"⟩,
    ⟨1,[(14,digits "2212012121202")],digits "200212200021"⟩,
    ⟨3,[(14,digits "221201212201221200202121"), (14,digits "121212020200121212020200121201220200")],digits "200122012201"⟩,
    ⟨1,[],digits "2002122012212002"⟩,
    ⟨3,[(14,digits "22120121220122120121220012120")],digits "21201"⟩,
    ⟨0,[],digits "2002122012212002"⟩,
    ⟨4,[(14,digits "22120121220122120121220012120"), (14,digits "121212020200121212020200121212020201221"), (14,digits "01220122120001220122120001220122120001220122021202")],digits "2002020012120"⟩]

private theorem goodwatch2 :
    valid (digits "2002020012120") (pattern 2) watch routewatch2=true := by
  decide +kernel

private def routewatch3 : List Hop := [
    ⟨2,[(14,digits "22120121220122021201")],digits "200122012201"⟩,
    ⟨1,[],digits "2002122012212002"⟩,
    ⟨3,[(14,digits "22120121220122120121220012120")],digits "2120"⟩,
    ⟨2,[(14,digits "22120121220121"), (14,digits "1212120202001212120202021")],digits "20021220002"⟩,
    ⟨1,[],digits "20021220002"⟩,
    ⟨2,[(14,digits "22120121220122120020")],digits "200202001"⟩,
    ⟨1,[],digits "20212121"⟩,
    ⟨4,[(14,digits "22120121220122222021"), (14,digits "12121202020012121202020012122000"), (14,digits "012201221200012201221200012201221200012120")],digits "1222"⟩]

private theorem goodwatch3 :
    valid (digits "1222") (pattern 3) watch routewatch3=true := by
  decide +kernel

private def routewatch4 : List Hop := [
    ⟨2,[(14,digits "22120121220122021212121")],digits "20012202021"⟩,
    ⟨1,[],digits "20021220012201"⟩,
    ⟨2,[(14,digits "22120121220122120021221")],digits "200202000"⟩,
    ⟨3,[(14,digits "22120121220122021201"), (14,digits "1212120202001212120202001220202")],digits "12221"⟩,
    ⟨1,[],digits "12221"⟩,
    ⟨1,[(14,digits "221201212120202")],digits "200212200021221200"⟩,
    ⟨1,[],digits "20020201220021221"⟩,
    ⟨3,[(14,digits "2212012122012202120121202002"), (14,digits "12121202020012121202020012202020202121222"), (14,digits "01220122120001220122120001220122120020201220122002122")],digits "2002122000212212002122121"⟩]

private theorem goodwatch4 :
    valid (digits "2002122000212212002122121") (pattern 4) watch routewatch4=true := by
  decide +kernel

private theorem tap (j : Fin 5) :
    Trio.Panel (pattern j) (markers j) (tape watch) 266 (base j) := by
  match j with
  | 0 => exact verify goodwatch0
  | 1 => exact verify goodwatch1
  | 2 => exact verify goodwatch2
  | 3 => exact verify goodwatch3
  | 4 => exact verify goodwatch4

private theorem sample (p : Distance x (n+1) (i+base a))
    (m : Mark (steps x (12*(i+base a))) (n+1) (markers a)) :
    steps x 192 n=decide (0<i) := by
  by_cases l : i<3
  · have t : Mark x (n+1) ((stack (i+base a)).reverse++markers a) := by
      refine ⟨p.future.join ?_⟩
      rw [List.length_reverse,stack,train_size]
      exact m.future
    have w : ∀a : Fin 5, ∀j : Fin 3,
        let trit := if 0<j.val then hot else if a=2 then cold else warm
        ((stack (j.val+base a)).reverse++markers a)[192]?=some trit ∧
          trit.bit=decide (0<j.val) := by decide +kernel
    exact (extract t 192 (w a ⟨i,l⟩).1).trans (w a ⟨i,l⟩).2
  have r : 14≤base a := (by decide +kernel : ∀j,14≤base j) a
  have e : i+base a=17+(i+base a-17) := by omega
  rw [e] at p
  have t : Mark x (n+1) (stack 17).reverse := ⟨p.split.1.future⟩
  rw [decide_eq_true (by omega : 0<i)]
  exact extract t 192 (q:=hot) (by decide +kernel)

theorem probeField (hn : 2≤n) (h : State x n i a) (l : drop x n=tape Op.read.tiles s) :
    steps x 192 (n+265)=decide (0<i) := by
  have e : Op.read.tiles=watch++Op.read.tiles.drop 8 := rfl
  rw [e,tape_append] at l
  obtain ⟨p,q⟩ := cross (tap a) hn h l
  exact sample (n:=n+265) p q

theorem read (hn : 2≤n) (h : State x n i a) (l : drop x n=Op.read.load s) :
    steps x 192 (n+265)=decide (0<i) ∧
    State (steps x 6216) (n+8912) i a ∧ drop (steps x 6216) (n+8912)=s :=
  ⟨probeField hn h l, Op.read.step hn h l (Nat.zero_le _)⟩

end Weight
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
