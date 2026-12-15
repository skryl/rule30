import Rule30.CyclicScanTape

/-! The same three stationary cells take every occupied pair.
After six more ticks, a negative mark on site 4 gates 1100 or 0011
on sites 6–9 or 8–11, according to the next pass's phase. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

def slot (x : Row) (j : Int) (q b : Bool) :=
  x j=q ∧ x (j+1)=q ∧ x (j+2)=b

def reaction (x : Row) (a : Bool) :=
  x 4=(!a) ∧ (a=true →
    x 6=true ∧ x 7=true ∧ x 8=false ∧ x 9=false ∧ x 10=true ∧ x 11=true)

def ray (n i : Nat) := east n i-665

private theorem codes (b : Bool) :
    (stamp b 12).testBit 163=b ∧ (stamp b 12).testBit 164=b ∧
    (stamp b 12).testBit 165=b ∧ (stamp b 12).testBit 481=false ∧
    (stamp b 12).testBit 482=false ∧ (stamp b 12).testBit 483=b := by
  cases b <;> decide +kernel

private theorem gates (b : Bool) :
    (stamp b 1).testBit 163=(!b) ∧ (stamp b 1).testBit 481=true ∧
    (b=true → (stamp b 1).testBit 165=true ∧ (stamp b 1).testBit 166=true ∧
      (stamp b 1).testBit 167=false ∧ (stamp b 1).testBit 168=false ∧
      (stamp b 1).testBit 169=true ∧ (stamp b 1).testBit 170=true) := by
  cases b <;> decide +kernel

private theorem old (b : Bool) :
    (stamp b 0).testBit 175=true ∧ (stamp b 0).testBit 176=true ∧
    (stamp b 0).testBit 177=true ∧ (stamp b 0).testBit 493=false ∧
    (stamp b 0).testBit 494=true ∧ (stamp b 0).testBit 495=false := by
  cases b <;> decide +kernel

theorem ready (u v : Input) (r : Pair) (t : Nat) (p : Nat)
    (l : t≤time (u++r::v).length u.length+516) (q : t%17=p%17) :
    let w := u++r::v
    let j := ray w.length u.length+t
    (∀ d : Nat, d≤16 →
      run (board w) t (j+↑d)=(stamp r.1 p).testBit (163+d)) ∧
    (∀ d : Nat, d≤16 →
      run (board w) t (j-510+↑d)=(stamp r.2 p).testBit (481+d)) := by
  obtain ⟨a,b⟩ := pending u v r t p l q
  dsimp only [ray]
  constructor <;> intro d h
  · have y := a (163+d) (by omega)
    rw [frame] at y
    exact Eq.trans (congrArg _ (by omega)) y
  have y := b (481+d) (by omega)
  rw [frame] at y
  exact Eq.trans (congrArg _ (by omega)) y

theorem beforeWrite (u v : Input) (r : Pair) :
    let w := u++r::v
    let j := ray w.length u.length+12
    slot (board w) j true true ∧
      board w (j-510)=false ∧ board w (j-510+1)=true ∧ board w (j-510+2)=false := by
  obtain ⟨a,b⟩ := ready u v r 0 0 (by omega) rfl
  obtain ⟨h,i,k,_⟩ := old r.1
  obtain ⟨_,_,_,m,n,p⟩ := old r.2
  dsimp only [run,Int.natCast_zero,Int.add_zero] at a b
  have f := (b 13 (by decide)).trans n
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · exact Eq.trans (congrArg _ (by omega)) ((a 12 (by decide)).trans h)
  · exact Eq.trans (congrArg _ (by omega)) ((a 13 (by decide)).trans i)
  · exact Eq.trans (congrArg _ (by omega)) ((a 14 (by decide)).trans k)
  · exact Eq.trans (congrArg _ (by omega)) ((b 12 (by decide)).trans m)
  · exact Eq.trans (congrArg _ (by omega)) f
  exact Eq.trans (congrArg _ (by omega)) ((b 14 (by decide)).trans p)

theorem slots (u v : Input) (r : Pair) (t : Nat)
    (l : t≤time (u++r::v).length u.length+516) (p : t%17=12) :
    let w := u++r::v
    let j := ray w.length u.length+t
    slot (run (board w) t) j r.1 r.1 ∧ slot (run (board w) t) (j-510) false r.2 := by
  obtain ⟨a,b⟩ := ready u v r t 12 l p
  obtain ⟨h,i,k,_⟩ := codes r.1
  obtain ⟨_,_,_,m,n,q⟩ := codes r.2
  exact ⟨⟨Eq.trans (congrArg _ (by omega)) ((a 0 (by decide)).trans h),
      (a 1 (by decide)).trans i,(a 2 (by decide)).trans k⟩,
    ⟨Eq.trans (congrArg _ (by omega)) ((b 0 (by decide)).trans m),
      (b 1 (by decide)).trans n,(b 2 (by decide)).trans q⟩⟩

theorem written (u v : Input) (r : Pair) :
    let w := u++r::v
    let j := ray w.length u.length+12
    slot (run (board w) 12) j r.1 r.1 ∧ slot (run (board w) 12) (j-510) false r.2 :=
  slots u v r 12 (by omega) rfl

theorem arrival (u v : Input) (r : Pair) :
    let w := u++r::v
    let t := time w.length u.length
    slot (run (board w) t) (-2) r.1 r.1 ∧ slot (run (board w) (t+510)) (-2) false r.2 := by
  let n := (u++r::v).length
  let t := time n u.length
  have h : t%17=12 := by unfold t time;omega
  have a := (slots u v r t (by unfold t n;omega) h).1
  have b := (slots u v r (t+510) (by unfold t n;omega) (by omega)).2
  have j : ray (u++r::v).length u.length+↑t= -2 := by unfold t n time ray east;omega
  rw [j] at a
  rw [show ray (u++r::v).length u.length+↑(t+510)-510= -2 by omega] at b
  exact ⟨a,b⟩

theorem gate (u v : Input) (r : Pair) :
    let w := u++r::v
    let t := time w.length u.length
    reaction (run (board w) (t+6)) r.1 ∧ reaction (run (board w) (t+510+6)) false := by
  let n := (u++r::v).length
  let t := time n u.length
  have h : t%17=12 := by unfold t time;omega
  have a := (ready u v r (t+6) 1 (by unfold t n;omega) (by omega)).1
  have b := (ready u v r (t+510+6) 1 (by unfold t n;omega) (by omega)).2
  have j : ray (u++r::v).length u.length+↑(t+6)=4 := by unfold t n time ray east;omega
  rw [j] at a
  rw [show ray (u++r::v).length u.length+↑(t+510+6)-510=4 by omega] at b
  obtain ⟨d,_,e⟩ := gates r.1
  refine ⟨⟨(a 0 (by decide)).trans d,?_⟩,
    ⟨(b 0 (by decide)).trans (gates r.2).2.1,fun q => Bool.noConfusion q⟩⟩
  intro q
  obtain ⟨g,k,m,z,o,p⟩ := e q
  exact ⟨(a 2 (by decide)).trans g,(a 3 (by decide)).trans k,
    (a 4 (by decide)).trans m,(a 5 (by decide)).trans z,
    (a 6 (by decide)).trans o,(a 7 (by decide)).trans p⟩

end Rule30.CyclicScan
