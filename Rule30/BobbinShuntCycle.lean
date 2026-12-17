import Rule30.BobbinShuntPort

/-! Physical launches for the two commands, the two producers, and the selected receiver on each sweep. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
open HiddenTile.Ivy.Fifo (Word line)
open Ring (Pair Bank stage tally)
open Counter (stock stockStep data inc value)
set_option Elab.async false
set_option maxRecDepth 12000

open Weft (Port)
variable {t u j : Nat} {i : Index} {l r : Bank} {c d : Pair}

theorem Signal.start {x : Word} (q : Signal x t u j) : field x t=some true := by
  obtain ⟨_,h,_⟩ := q
  obtain ⟨_,_,_,e,_⟩ := h.route
  rw [field,e]
  rfl

variable (p : Port) (x y : Word)

structure Cycle (t u : Nat) (i : Index) (l : Bank) (c d : Pair) : Prop
    extends Link (loaded p x y) t u i l c d where
  lowTest : Writes p x y (lowPort t i l) d.2 [false]
  highTest : Writes p x y (highPort t i l) d.1 [false]
  lowProducer : Writes p x y (lowSent t i l c) true (birth (kind i c false))
  highProducer : Writes p x y (highSent t i l c) true (birth (kind i c true))
  output : Writes p x y (u+hdest i l d) true (result d)
  lowResult : Writes p x y (lowPort u (i+1) l) (!d.2) [false]
  highResult : Writes p x y (highPort u (i+1) l) (d.1 ^^ d.2) [false]

theorem actual (e : p.accept x=false) (a : Link (loaded p x y) t u i l c d)
    (b : phase u=phi (i+1)) : Cycle p x y t u i l c d := by
  obtain ⟨m,n⟩ := ports b l
  refine ⟨a,write _ _ _ e a.reads.1 ?_,write _ _ _ e a.reads.2 ?_,
    write _ _ _ e a.ls.start ?_,write _ _ _ e a.hs.start ?_,
    write _ _ _ e a.hs.base.2.1 ?_,write _ _ _ e a.answer.1 ?_,write _ _ _ e a.answer.2 ?_⟩
  · rw [a.first];rfl
  · rw [a.second];rfl
  · rw [a.lp]
  · rw [a.hp]
  · rw [a.hsPhase,packet]
  · rw [m];rfl
  · rw [n];rfl

theorem automatic (e : p.accept x=false) (h : p.code x y=seed (l++c::r)) (n : Nat) :
    let w := l++c::r
    Cycle p x y (atSweep p x y w n) (atSweep p x y w (n+1)) (stage n) l c (value c n) :=
  actual p x y e (machine p x y e h n).1 (installed p x y e h (n+1)).2.2.1.atPhase

theorem schedule (n : Nat) :
    let w := l++c::r
    let i := stage n
    let t := atSweep p x y w n
    let u := atSweep p x y w (n+1)
    t<lowPort t i l ∧ lowPort t i l<lowSent t i l c ∧
    lowSent t i l c<highPort t i l ∧ highPort t i l<highSent t i l c ∧
    highSent t i l c<u ∧ u<u+hdest i l (value c n) := by
  have a := dates (stage n)
  have b := order (stage n) c
  have f := dates (stage n+1)
  dsimp only [lowPort,highPort,lowSent,highSent,hdest,atSweep,work]
  rw [time,work,List.length_append,List.length_cons]
  omega


end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
