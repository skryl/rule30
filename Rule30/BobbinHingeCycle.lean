import Rule30.BobbinHingeFeedback

/-! After the finite test, every register still issues the three possible replies within any four consecutive sweeps. The observer reconstructs these commands from the alarm orbit. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Tape State phase scan turns stamp)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
set_option Elab.async false
set_option maxRecDepth 12000

open Fifo.Gear
open Fifo.Gear.Ring (Bank Pair stage)
open Fifo.Gear.Shunt (page Link Broadcast lowPort highPort lowSent highSent
    kind hdest result channel)
variable {l r : Bank} {c d : Pair} {t u : Nat} {i : Index}

structure Cycle (p : Test) (x : Word) (t u : Nat) (i : Index) (l : Bank) (c d : Pair) : Prop
    extends Link (p.input x) t u i l c d where
  lowTest : Command p x (lowPort t i l) 3 d.2 [false]
  highTest : Command p x (highPort t i l) 3 d.1 [false]
  lowProducer : Command p x (lowSent t i l c) (kind i c false) true (Fifo.birth (kind i c false))
  highProducer : Command p x (highSent t i l c) (kind i c true) true (Fifo.birth (kind i c true))
  output : Command p x (u+hdest i l d) (channel d) true (result d)
  lowResult : Command p x (lowPort u (i+1) l) 3 (!d.2) [false]
  highResult : Command p x (highPort u (i+1) l) 3 (d.1 ^^ d.2) [false]

theorem cycle (p : Test) (x : Word) (e : p.accept x=false)
    (a : Link (p.input x) t u i l c d) (b : phase u=phi (i+1)) :
    Cycle p x t u i l c d := by
  obtain ⟨m,n⟩ := Shunt.ports b l
  have g := forever p x e
  exact ⟨a,command _ _ (g _) a.first a.reads.1 rfl,command _ _ (g _) a.second a.reads.2 rfl,
    command _ _ (g _) a.lp a.ls.start rfl,command _ _ (g _) a.hp a.hs.start rfl,
    command _ _ (g _) a.hsPhase a.hs.base.2.1 (Shunt.packet d),
    command _ _ (g _) m a.answer.1 rfl,command _ _ (g _) n a.answer.2 rfl⟩

variable (q : Job) (f : Word → Bool) (x : Word)

theorem automatic (e : f x=false) (a : q.destination=Shunt.seed (l++c::r))
    (n : Nat) :
    let w := l++c::r
    let t := sweepAt q f x w n
    let u := sweepAt q f x w (n+1)
    Cycle (task q f) x t u (stage n) l c (Counter.value c n) ∧
      Broadcast (seed q f x) t u (stage n) l r c :=
  ⟨cycle _ _ e (connection q f x e a n).1 (present q f x e a (n+1)).2.2.1.atPhase,
   (connection q f x e a n).2.1⟩

theorem beyond (e : f x=false) (a : q.destination=Shunt.seed (l++c::r))
    (h : Nat) (d : Pair) :
    let p := task q f
    let n := h+Weft.Deadline.budget (encoding p) x
    let w := l++c::r
    ∃j,n<j ∧ j≤n+4 ∧
      let t := sweepAt q f x w j
      let u := sweepAt q f x w (j+1)
      n<time p x t ∧ seen p x t (page (stage j) w) ∧
      Cycle p x t u (stage j) l c d ∧
      Broadcast (seed q f x) t u (stage j) l r c ∧
      ∀s,¬Watched.alarm.fires (run (row p x) s) := by
  let n := h+Weft.Deadline.budget (encoding (task q f)) x
  obtain ⟨j,g,k,b⟩ := Shunt.visits c d (n+1)
  have y := present q f x e a j
  obtain ⟨u,v⟩ := automatic q f x e a j
  rw [b] at u
  exact ⟨j,g,by change j≤n+4;omega,Nat.lt_of_lt_of_le g y.2.1,y.2.2.2,u,v,quiet _ _ e⟩


end Rule30.ForwardLoom.Bobbin.Hinge
