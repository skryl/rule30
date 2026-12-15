import Rule30.DoubleTapeProbeSeven

/-! A single live zero bit reaches the three higher taps. The
low write is a hold on zero and a toggle otherwise. The middle
cell takes its XOR with that actual low write. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Seven
open Ruler Receiver.Wave.Dispatch
set_option Elab.async false

def first (u z : Bool) := u ^^ !z
def prior (u v w : Bool) := w ^^ (!u && v)
def bridge (u z : Bool) := u || !z
def last (u v w z : Bool) := prior u v w ^^ (v || bridge u z)
def image (u v w z : Bool) := (prior u v w).toNat + 2*v.toNat +
  4*(bridge u z).toNat + 8 + 48*(first u z).toNat

structure Signal (x : Row) (u v w z : Bool) : Prop where
  low : frame x 20 (-12)=first u z
  copy : frame x 20 (-13)=frame x 20 (-12)
  mid : frame x 22 (-16)=(v ^^ frame x 20 (-12))
  top : frame x 21 (-17)=last u v w z

variable {x : Row} {m n : Nat} {u v w z : Bool}

private theorem firstTen (h : Ready x m n) :
    Fits (frame x 11) (-17) 18 (Wheel.panel (head m) 15 (sample x)) := by
  have g : ∀ a b c, let d := bits a b c
    d<2^15 ∧ 15≤Quick.clear (d ||| (3415 <<< 15)) 27 9 ∧
    17≤Quick.clear (nine d 15) 19 2 := by decide +kernel
  obtain ⟨r,s,t⟩ := g (low m) (mid m) (top m)
  exact Wheel.probe (w:=15) h.2 h.1.probe.1 r s t

private theorem zeroCone
    (h : Fits x (-17) 18 (Wheel.panel (bits u v w) 15 true)) :
    Fits (frame x 9) (-17) 6 (image u v w true) := by
  have q : ∀ a b c, let d := Wheel.panel (bits a b c) 15 true
    6≤Quick.clear d 18 9 ∧ LowEq (evolve d 9) (image a b c true) 6 := by decide +kernel
  intro j hj
  exact (Quick.reveal h 9 j (Nat.lt_of_lt_of_le hj (q u v w).1)).trans ((q u v w).2.read j hj)

private theorem liveCone (h : Ready x m n) (p : n≠0) :
    Fits (frame x 20) (-17) 6 (image (low m) (mid m) (top m) false) := by
  have a : Fits (clearEast x) (-17) 15 (head m) :=
    fun i hi => (if_pos (by omega)).trans (h.2 _ hi)
  have b : Fits (clearEast x) (-2) 13 3415 :=
    fun i hi => (if_pos (by omega)).trans (h.1.1 _ hi)
  have c : Fits (clearEast x) 11 18 146105 := by
    intro i hi
    rw [clearEast,if_neg (by omega)]
    exact (show ∀ j : Fin 18, stock 0 (11+↑j.val-16)=(146105:Nat).testBit j.val
      by decide +kernel) ⟨i,hi⟩
  have e := a.join (b.join c (by decide))
    ((show ∀ r s t, bits r s t<2^15 by decide) (low m) (mid m) (top m))
  have q : ∀ r s t, LowEq
      (evolve (bits r s t ||| ((3415 ||| (146105 <<< 13)) <<< 15)) 20)
      (image r s t false) 6 := by decide +kernel
  intro j hj
  rw [h.1.west (m:=1) (by omega) _ (by decide) _ (by omega)]
  exact (Receiver.Wave.Dispatch.read e 20 j (by omega)).trans
    ((q (low m) (mid m) (top m)).read j hj)

private theorem makes (h : Fits (frame x 20) (-17) 6 (image u v w z)) :
    Signal x u v w z := by
  have e : ∀ a b c d, let f := image a b c d
    f.testBit 5=first a d ∧ f.testBit 4=first a d ∧
    (evolve f 2).testBit 1=(b ^^ first a d) ∧
    (evolve f 1).testBit 0=last a b c d := by decide +kernel
  obtain ⟨l,r,s,t⟩ := e u v w z
  have f : frame x 20 (-12)=first u z := (h 5 (by decide)).trans l
  refine ⟨f,((h 4 (by decide)).trans r).trans f.symm,?_,?_⟩
  · rw [show 22=20+2 by decide,Ruler.add,f]
    exact (Receiver.Wave.Dispatch.read h 2 1 (by decide)).trans s
  rw [show 21=20+1 by decide,Ruler.add]
  exact (Receiver.Wave.Dispatch.read h 1 0 (by decide)).trans t

theorem Ready.layout (h : Ready x m n) :
    Fits (frame x 20) (-17) 6 (image (low m) (mid m) (top m) (decide (n=0))) := by
  by_cases q : n=0
  · have g := firstTen h
    rw [h.1.probe.2,Bool.false_xor,decide_eq_true q] at g
    rw [decide_eq_true q,show 20=11+9 by decide,Ruler.add]
    exact zeroCone g
  rw [decide_eq_false q]
  exact liveCone h q

theorem Ready.signal (h : Ready x m n) :
    Signal x (low m) (mid m) (top m) (decide (n=0)) := makes h.layout

/-- Flip only the moving zero sample at tick 11 of a positive
opening. The same terminal-branch write follows at all three sites. -/
theorem Ready.forceZero (h : Ready x m n) (p : n≠0) :
    let y := flip (frame x 11) 0
    frame y 9 (-12)=low m ∧
    frame y 11 (-16)=(mid m ^^ low m) ∧
    frame y 10 (-17)=(top m ^^ low m) := by
  have g := firstTen h
  rw [h.1.probe.2,Bool.false_xor,decide_eq_false p] at g
  have q : Fits (flip (frame x 11) 0) (-17) 18 (Wheel.panel (head m) 15 true) := by
    have e : ∀ a b c, ∀ j : Fin 18,
        let f := (Wheel.panel (bits a b c) 15 false).testBit j.val
        (if j.val=17 then !f else f)=(Wheel.panel (bits a b c) 15 true).testBit j.val :=
      by decide +kernel
    intro j hi
    rw [flip,g j hi]
    simp only [show ((-17:Int)+↑j=0) ↔ j=17 by omega]
    exact e _ _ _ ⟨j,hi⟩
  have r := zeroCone q
  have t : ∀ a b c, let f := image a b c true
    f.testBit 5=a ∧ (evolve f 2).testBit 1=(b ^^ a) ∧ (evolve f 1).testBit 0=(c ^^ a) :=
    by decide +kernel
  obtain ⟨i,j,k⟩ := t (low m) (mid m) (top m)
  refine ⟨(r 5 (by decide)).trans i,?_,?_⟩
  · rw [show 11=9+2 by decide,Ruler.add]
    exact (Receiver.Wave.Dispatch.read r 2 1 (by decide)).trans j
  rw [show 10=9+1 by decide,Ruler.add]
  exact (Receiver.Wave.Dispatch.read r 1 0 (by decide)).trans k

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Seven
