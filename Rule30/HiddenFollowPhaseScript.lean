import Rule30.HiddenFollowPhaseRestCheck

/-!
The original two commands and the 246-cell identity can be
interleaved freely. Each finite script is followed by infinitely
many copies of command one.
-/
namespace Rule30.HiddenFollow.Phase
open HiddenTile
open Ruler (frame)

namespace Rest
open Fir (view)
open Packet (Has evolve)

theorem flight {x : Row} {j : Int} {s : State} (h : s.On x j) (r : Quiet x j s.phase) :
    s.On (frame x 180) (j-246) ∧
    ∀ i<180, Border (frame x i) (j-246) (s.phase+24+i) := by
  have f : Has (view x (j-246)) 0 246 (body s.phase) := by
    intro i l
    rw [view,Int.zero_add]
    exact (r i l).symm
  have u : Has (view x (j-246)) (0+↑(246:Nat)) s.width s.code := by
    intro i l
    rw [view,show j-246+(0+↑(246:Nat)+↑i)=j+↑i by omega]
    exact (h i l).symm
  have g := verified s
  rw [accepts,Bool.and_eq_true] at g
  obtain ⟨a,b⟩ := (TagRelay.Sixteen.Ending.begin (f.append u)).advance g.2
  rw [Tap.plane] at a
  constructor
  · intro i l
    have w := a i l
    rw [Int.zero_add] at w
    exact w.symm
  intro i l
  refine ⟨evolve (start s) i,?_,cleared g.1 l⟩
  intro k v
  have z := b i l k v
  rw [Tap.plane] at z
  exact z

end Rest

namespace Script

inductive Symbol where
  | bit (b : Bool)
  | rest
  deriving DecidableEq

namespace Symbol

def width : Symbol → Nat
  | .bit b => span b
  | .rest => 246

def shift : Symbol → Nat
  | .bit _ => 13
  | .rest => 24

def word : Symbol → Nat → Nat
  | .bit b => body b
  | .rest => Rest.body

def dest (a : Symbol) (s : State) : State := match a with
  | .bit b => s.next b
  | .rest => s

def duration (a : Symbol) (s : State) : Nat := match a with
  | .bit b => s.cost b
  | .rest => 180

def At (a : Symbol) (x : Row) (j : Int) (p : Nat) :=
  Strip x (j-↑a.width) a.width (a.word p)

variable {x : Row} {a : Symbol} {j : Int} {s : State} {p q t : Nat}

theorem cycle (a : Symbol) (s : State) :
    (s.phase+a.shift+a.duration s)%34=(a.dest s).phase%34 := by
  cases a with
  | bit b => exact s.cycle b
  | rest => cases s <;> decide

theorem At.west (h : a.At x j p) : Border x (j-↑a.width) (p+a.shift) := by
  cases a with
  | bit b => exact exposed (b:=b) h
  | rest => exact Rest.Quiet.west h

theorem At.rephase (h : a.At x j p) (l : p%34=q%34) : a.At x j q := by
  cases a <;> simp only [At,word,body,Rest.body,l] at h ⊢ <;> exact h

theorem At.next (h : a.At (frame x t) j p) (e : Border (frame x t) j p) :
    a.At (frame x (t+1)) j (p+1) := by
  cases a with
  | bit b =>
    have r : Cold (frame x t) j p [b] := by rw [Cold];exact ⟨h,trivial⟩
    have z := r.advance e
    rw [Cold] at z
    exact z.1
  | rest => exact Rest.Quiet.next h e

theorem At.go (r : a.At x j s.phase) (h : s.On x j) :
    (a.dest s).On (frame x (a.duration s)) (j-↑a.width) ∧
    ∀ i<a.duration s, Border (frame x i) (j-↑a.width) (s.phase+a.shift+i) := by
  cases a with
  | bit b => exact route h r (Phase.verified s b)
  | rest => exact Rest.flight h r

end Symbol

def Deck (x : Row) (j : Int) (p : Nat) : List Symbol → Prop
  | [] => Tap.Supply x j p
  | a::v => a.At x j p ∧ Deck x (j-↑a.width) (p+a.shift) v

variable {x : Row} {v : List Symbol} {j : Int} {p q t : Nat}

theorem Deck.rephase (h : Deck x j p v) (l : p%34=q%34) : Deck x j q v := by
  induction v generalizing j p q with
  | nil => exact fun n => (h n).rephase l
  | cons a v ih =>
    rw [Deck] at h ⊢
    exact ⟨h.1.rephase l,ih h.2 (by omega)⟩

theorem Deck.advance (h : Deck (frame x t) j p v) (e : Border (frame x t) j p) :
    Deck (frame x (t+1)) j (p+1) v := by
  induction v generalizing j p with
  | nil => exact fun n => (h n).advance e
  | cons a v ih =>
    rw [Deck] at h ⊢
    rw [show p+1+a.shift=p+a.shift+1 by omega]
    exact ⟨h.1.next e,ih h.2 h.1.west⟩

theorem Deck.wait (h : Deck x j p v) (e : ∀ i<t, Border (frame x i) j (p+i)) :
    Deck (frame x t) j (p+t) v := by
  induction t with
  | zero => rw [Ruler.origin];exact h
  | succ t ih => exact (ih (fun i l => e i (by omega))).advance (e t (by omega))

end Script
end Rule30.HiddenFollow.Phase
