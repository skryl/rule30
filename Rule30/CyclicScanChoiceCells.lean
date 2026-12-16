import Rule30.CyclicScanChoiceReport

/-! Write and carry literal 10 blocks. The optional one-letter
prefix uses a separate low slot. All three cells of each physical slot
have the same initial contents for both values of the corresponding bit. -/
namespace Rule30.CyclicScan.Choice
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

open Ruler (frame)

def stream (r : Nat) (b : Bool) (p : Input) :=
  run (setup p (links r p.length) b)
def headAt (r m : Nat) := portAt (links r m)-149
def top (m i : Nat) := 221*m+14076*i+367
def frontAt (m : Nat) := 221*m+1421
def patch (x : Row) (j : Int) (a b c : Bool) := x j=a ∧ x (j+1)=b ∧ x (j+2)=c

variable (r : Nat) (b : Bool)

theorem cells (u v : Input) (a : Pair) (t q : Nat)
    (l : t<entry (u++a::v).length u) (f : t%17=q%17) :
    let p := u++a::v
    let i := east p.length u.length+headAt r p.length+2+↑t
    HiddenTile.Strip (stream r b p t) (i-828) 828 (stamp a.1 q) ∧
    HiddenTile.Strip (stream r b p t) (i-1656) 828 (stamp a.2 q) := by
  let p := u++a::v
  obtain ⟨z,y⟩ := two (waiting u (a::v) t l) f
  have bound : Gate.lip p.length+147≤east p.length u.length-1656 := by
    unfold Gate.lip Gate.write Gate.stage east p
    simp only [List.length_append,List.length_cons];omega
  have line (j : Int) (h : east p.length u.length-1656≤j) :
      stream r b p t (j+headAt r p.length+2+↑t)=frame (raw p) t j := by
    have e := CyclicScan.Canal.above p (portAt (links r p.length)) (target (links r p.length) b)
      t (j+headAt r p.length+2) (by unfold headAt;omega)
    rw [show j+headAt r p.length+2+147-portAt (links r p.length)=j by
      unfold headAt;omega] at e
    exact e
  dsimp only
  constructor <;> intro i hi
  · rw [show east (u++a::v).length u.length+headAt r (u++a::v).length+2+↑t-828+↑i=
      (east p.length u.length-828+↑i)+headAt r p.length+2+↑t by unfold p;omega,
      line _ (by omega)]
    exact z i hi
  rw [show east (u++a::v).length u.length+headAt r (u++a::v).length+2+↑t-1656+↑i=
    (east p.length u.length-1656+↑i)+headAt r p.length+2+↑t by unfold p;omega,
    line _ (by omega)]
  exact y i hi

private theorem bits (a : Bool) :
    (stamp a 0).testBit 617=false ∧ (stamp a 0).testBit 618=false ∧
    (stamp a 0).testBit 619=false ∧ (stamp a 10).testBit 369=a ∧
    (stamp a 10).testBit 370=false ∧ (stamp a 10).testBit 371=a ∧
    (stamp a 16).testBit 363=(!a) := by cases a <;> decide +kernel

private theorem low (a : Bool) :
    (stamp a 0).testBit 391=true ∧ (stamp a 0).testBit 392=false ∧
    (stamp a 0).testBit 393=false ∧ (stamp a 10).testBit 143=false ∧
    (stamp a 10).testBit 144=false ∧ (stamp a 10).testBit 145=a := by
  cases a <;> decide +kernel

theorem block (u v : Input) (a : Pair) :
    let p := u++a::v
    let d := top p.length u.length
    let j := headAt r p.length
    let y := stream r b p
    patch (y 0) (j-↑d+248) false false false ∧
    patch (y 248) (j-↑d+248) a.1 false a.1 ∧
    patch (y d) j a.1 false a.1 ∧ y (d+6) j=(!a.1) := by
  let n := (u++a::v).length
  let d := top n u.length
  have k : u.length<n := by simp [n]
  have l : d+6<entry (u++a::v).length u := by
    have := clearance n u.length k
    change _<entry n u
    unfold entry d top time at *
    omega
  have h : d%17=10 := by unfold d top;omega
  have e := (cells r b u v a 0 0 (by omega) rfl).1
  have f := (cells r b u v a 248 10 (by unfold d top at *;omega) rfl).1
  have g := (cells r b u v a d 10 (by omega) h).1
  have m := (cells r b u v a (d+6) 16 l (by omega)).1
  obtain ⟨a0,a1,a2,z0,z1,z2,zz⟩ := bits a.1
  dsimp only
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · exact Eq.trans (congrArg _ (by unfold east top;omega)) ((e 617 (by decide)).trans a0)
  · exact Eq.trans (congrArg _ (by unfold east top;omega)) ((e 618 (by decide)).trans a1)
  · exact Eq.trans (congrArg _ (by unfold east top;omega)) ((e 619 (by decide)).trans a2)
  · exact Eq.trans (congrArg _ (by unfold east top;omega)) ((f 369 (by decide)).trans z0)
  · exact Eq.trans (congrArg _ (by unfold east top;omega)) ((f 370 (by decide)).trans z1)
  · exact Eq.trans (congrArg _ (by unfold east top;omega)) ((f 371 (by decide)).trans z2)
  · exact Eq.trans (congrArg _ (by unfold east d n top;omega)) ((g 369 (by decide)).trans z0)
  · exact Eq.trans (congrArg _ (by unfold east d n top;omega)) ((g 370 (by decide)).trans z1)
  · exact Eq.trans (congrArg _ (by unfold east d n top;omega)) ((g 371 (by decide)).trans z2)
  · exact Eq.trans (congrArg _ (by unfold east d n top;omega)) ((m 363 (by decide)).trans zz)

theorem header (v : Input) (a : Bool) :
    let p := (false,a)::v
    let d := frontAt p.length
    let j := headAt r p.length
    let y := stream r b p
    patch (y 0) (j-↑d+248) true false false ∧
    patch (y 248) (j-↑d+248) false false a ∧
    patch (y d) j false false a := by
  let n := ((false,a)::v).length
  let d := frontAt n
  have l : d<entry ([]++(false,a)::v).length [] := by
    unfold entry d frontAt n
    simp only [List.nil_append,List.length_cons]
    omega
  have h : d%17=10 := by unfold d frontAt;omega
  have e := (cells r b [] v (false,a) 0 0 (by omega) rfl).2
  have f := (cells r b [] v (false,a) 248 10 (by unfold d frontAt at *;omega) rfl).2
  have g := (cells r b [] v (false,a) d 10 l h).2
  obtain ⟨a0,a1,a2,z0,z1,z2⟩ := low a
  dsimp only
  simp only [List.nil_append,List.length_nil] at e f g
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · exact Eq.trans (congrArg _ (by unfold east frontAt;omega)) ((e 391 (by decide)).trans a0)
  · exact Eq.trans (congrArg _ (by unfold east frontAt;omega)) ((e 392 (by decide)).trans a1)
  · exact Eq.trans (congrArg _ (by unfold east frontAt;omega)) ((e 393 (by decide)).trans a2)
  · exact Eq.trans (congrArg _ (by unfold east frontAt;omega)) ((f 143 (by decide)).trans z0)
  · exact Eq.trans (congrArg _ (by unfold east frontAt;omega)) ((f 144 (by decide)).trans z1)
  · exact Eq.trans (congrArg _ (by unfold east frontAt;omega)) ((f 145 (by decide)).trans z2)
  · exact Eq.trans (congrArg _ (by unfold east d n frontAt;omega)) ((g 143 (by decide)).trans z0)
  · exact Eq.trans (congrArg _ (by unfold east d n frontAt;omega)) ((g 144 (by decide)).trans z1)
  · exact Eq.trans (congrArg _ (by unfold east d n frontAt;omega)) ((g 145 (by decide)).trans z2)

end Rule30.CyclicScan.Choice
