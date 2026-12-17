import Rule30.BobbinShuntReply
import Rule30.BobbinWeftResult

/-! Install the switching array on the negative branch of the ordinary five. Use the same fixed stationary detector. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
open HiddenTile.Ivy.Fifo (Word line)
open Ring (Pair Bank stage tally)
open Counter (stock stockStep data inc value)
set_option Elab.async false
set_option maxRecDepth 12000

open Weft (Port readings)
open HiddenTile.Ivy.Fifo (tick takeOne table)

def device (f : Word → Bool) (s : List (Word → Word → Pair)) : Port where
  accept := f
  code x y := seed (readings s x y)
  size := 45520*s.length+7659
  width x y := by
    rw [seed,List.length_append,bodySize,trailerSize,readings,List.length_map]
    rfl
  safe _ _ _ := live _

theorem enough (w : Bank) (n : Nat) :
    (seed w).length+n≤time w n := by
  have e : (seed w).length=start w := by
    rw [seed,List.length_append,bodySize,trailerSize]
    rfl
  rw [e]
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have g : ∀i,0<Ring.cost i := by decide
    have := g (stage n)
    rw [time]
    omega

theorem sync {u v : Bank} (h : u.length=v.length) (n : Nat) : time u n=time v n := by
  induction n with
  | zero => rw [time,time,start,start,h]
  | succ n ih => rw [time,time,ih,work,work,h]

variable (p : Port) (x y : Word) {l r w : Bank} {c : Pair}

def loaded := Weft.seed p.task x y
def atSweep (w : Bank) (n : Nat) := p.offset x y+time w n

theorem installed (e : p.accept x=false) (h : p.code x y=seed w) (n : Nat) :
    let t := atSweep p x y w n
    n≤t ∧ n≤Weft.time p.task x y t ∧
    Visible (loaded p x y) w (stage n) t ∧ Weft.seen p.task x y t (page (stage n) w) := by
  have g := enough w n
  have q := p.tracks x y e (time w n) (by rw [h];omega)
  have a := runs w n
  rw [h,a.atWord,a.atPhase] at q
  have j : n≤atSweep p x y w n := by unfold atSweep;omega
  exact ⟨j,Nat.le_trans j (Weft.elapsed p.task x y e _),⟨q.1,q.2⟩,
    Weft.read _ _ _ (Weft.forever p.task x y e _) q.2⟩

theorem machine (e : p.accept x=false) (h : p.code x y=seed (l++c::r)) (n : Nat) :
    let w := l++c::r
    let i := stage n
    let t := atSweep p x y w n
    let u := atSweep p x y w (n+1)
    Link (loaded p x y) t u i l c (value c n) ∧
      ∀d,let z := force (line source (loaded p x y) t) i l d
         (∃a,line source a t=z) ∧
         ∀a,line source a t=z → Link a t u i l c d := by
  have q := (installed p x y e h n).2.2.1
  dsimp only
  have f : atSweep p x y (l++c::r) (n+1)=atSweep p x y (l++c::r) n+
      (work (l++c::r)+Ring.cost (stage n)) := by rw [atSweep,time,←Nat.add_assoc];rfl
  rw [f,←Counter.state]
  exact ⟨renew q,variations q⟩

structure Writes (j : Nat) (b : Bool) (v : Word) : Prop where
  head : Weft.Head p.task x y j b
  packet : table source j=v
  append : ∃u,Weft.seen p.task x y j (b::u) ∧
    Weft.seen p.task x y (j+1) (u++(if b then v else []))

theorem write (e : p.accept x=false) {j : Nat} {b : Bool} {v : Word}
    (a : field (loaded p x y) j=some b) (f : birth (phase j)=v) :
    Writes p x y j b v := by
  have m := Weft.forever p.task x y e
  have g : table source j=v := f
  unfold field loaded at a
  cases t : line source (Weft.seed p.task x y) j with
  | nil => rw [t] at a;contradiction
  | cons d u =>
    rw [t] at a
    have k : d=b := Option.some.inj a
    rw [k] at t
    refine ⟨⟨u,t⟩,g,u,Weft.read _ _ _ (m _) t,Weft.read _ _ _ (m _) ?_⟩
    rw [tick,t,g]
    cases b <;> simp [takeOne]


end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
