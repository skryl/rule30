import Rule30.TrackSpoolDuoBoard
import Rule30.TrackSpoolQuadHistory

/-! The first command is observed at T−5, using the low
carry bit and the local one-hot symbol. The second command
will be observed at T'−6 on the same strip. -/
namespace Rule30.TrackSpool.Duo.Middle
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
open Quad (Q Live)
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {α : Type}
abbrev Plan (α : Type) := Bool → Sym α → Word
def Fits (f : Plan α) (r : Nat) := ∀b t,(f b t).length<r
def point (z : Int) (r j : Nat) (b : Bool) (i : Nat) :=
  Quad.pairAt (Quad.unitAt (locate z r j) i) b.toNat
def tap (y : Row) (s : Nat) (z : Int) (r j : Nat) (b : Bool) (i : Nat) (v : Bool) :=
  y (point z r j b i-↑(if v then 33 else 7 : Nat)+↑(s+1:Nat))
def packet (y : Row) (s : Nat) (z : Int) (r j : Nat) (b : Bool) (w : Word) :=
  let f := tap y s z r j b
  if f 0 true then List.ofFn (fun i : Fin w.length => f (i.val+1) w[i]) else []
def group (a : Alphabet α) (r : Nat) (y : Row) (s : Nat) (z : Int) (f : Plan α) (j : Nat) :=
  let h := fun b => packet y s z r j b (f b (symbol a j))
  h false ++ h true
def read (a : Alphabet α) (r : Nat) (y : Row) (s : Nat) (z : Int) (f : Plan α) :=
  (List.range (a.B/2)).flatMap (group a r y s z f)
def display (a : Alphabet α) (r : Nat) (y : Row) (s : Nat) (z : Int) (f : Plan α) :
    Nat → Word
  | 0 => []
  | n+1 => read a r y s z f ++ display a r y s (next a r z) f n
def flag (y : Row) (s : Nat) (z : Int) (a : Alphabet α) (c : Controller α) (n : Nat) :=
  y (finish a (radius a c) (z-8) n-6+↑(s+1:Nat))

variable {a : Alphabet α} {c : Controller α} {u : Sym α → Action} {t : Sym α}
  {x : Row} {z : Int} {s r i j : Nat} {q : Q} {f : Plan α}
  {v : List (Sym α)} {w : Word}

theorem seen (g : Live x s z q (unit a r u t)) (l : j<a.B/2) (h : i<r) (b v : Bool) :
    tap (run x (s+1)) s z r j b i v=(v && decide (q.lo=b ∧ a.place t=j)) := by
  have k : (List.range (a.B/2))[j]?=some j := by simp [l]
  have d := index (w:=gate (u t)) (n:=a.place t) g k h
  have y := Quad.blocks (n:=4) (b:=decide (a.place t=j)) d (i:=b.toNat) (by cases b <;> decide)
  have r₀ := Quad.head (u:=Quad.token (decide (a.place t=j)))
    (v:=Quad.token (!decide (a.place t=j))) y
  obtain ⟨_,a₁,_,a₂⟩ := Quad.History.pin (Quad.turn q b.toNat) (decide (a.place t=j))
  cases v
  · exact Option.some.inj ((Quad.History.stage r₀ (i:=7) (by rw [Quad.tokenWidth];decide)).symm.trans a₁)
  have d₁ := Option.some.inj ((Quad.History.stage r₀ (i:=33) (by rw [Quad.tokenWidth];decide)).symm.trans a₂)
  have e : ((! (Quad.turn q b.toNat).lo) && decide (a.place t=j))=
      (true && decide (q.lo=b ∧ a.place t=j)) := by
    rcases q with ⟨k,l⟩
    cases b <;> cases k <;> simp [Quad.turn,Quad.rotate]
  exact d₁.trans e

theorem material (g : Live x s z q (unit a r u t)) (l : j<a.B/2) (h : w.length<r)
    (b : Bool) :
    packet (run x (s+1)) s z r j b w=if q.lo=b ∧ a.place t=j then w else [] := by
  rw [packet,seen g l (show 0<r by omega)]
  simp only [Bool.true_and,decide_eq_true_eq]
  split
  · rename_i e
    apply List.ext_getElem (by simp)
    intro i u h₀
    rw [List.getElem_ofFn,seen g l (by simp;omega),decide_eq_true e,Bool.and_true];rfl
  rfl

theorem marked (g : Live x s z q (unit a r u t)) (l : j<a.B/2) (h : Fits f r) :
    group a r (run x (s+1)) s z f j=if a.place t=j then f q.lo t else [] := by
  have e (b : Bool) := material g l (h b (symbol a j)) b
  simp only [group,e]
  by_cases p : a.place t=j
  · subst j;cases q.lo <;> simp [named]
  simp [p]

theorem decoded (g : Live x s z q (unit a r u t)) (h : Fits f r) :
    read a r (run x (s+1)) s z f=f q.lo t :=
  onlyOne (a.inside t) (fun _ l => marked g l h)

theorem complete (g : Live x s z q (strip a r u v)) (h : Fits f r) :
    display a r (run x (s+1)) s z f v.length=output u (fun q => f q.lo) q v := by
  induction v generalizing z q with
  | nil => rfl
  | cons t v ih =>
    rw [List.length_cons,display,decoded (first g) h,ih (passed g),output]

theorem terminal (g : ReadyAt a c x s z v) :
    flag (run x (s+1)) s z a c v.length=carry c false v := by
  have h := Quad.jump (v:=Quad.terminal) (branch g false)
    (carryOut a (radius a c) (action a c false) zero v)
  rw [record,total] at h
  have d := Quad.head (u:=Quad.token true) (v:=Quad.bits "111") h
  have e := Option.some.inj ((Quad.History.stage d (i:=6)
    (by rw [Quad.tokenWidth];decide)).symm.trans
    (Quad.History.pin (scan (action a c false) zero v) true).1)
  rw [low] at e
  exact e

end Rule30.TrackSpool.Duo.Middle
