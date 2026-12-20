import Rule30.HiddenFollowUnaryOrbit

/-!
A finite succession of read and unary function sections. This
variant keeps the entire terminal clock history even when the
intermediate phases and elapsed times are data dependent.
-/
namespace Rule30.HiddenFollow.Phase.Tally
open HiddenTile
open Ruler (frame)
open Unary (Op Panel Read)
open Bridge (Arrival)

inductive Section where
  | sample
  | panel (a : Op)
  deriving DecidableEq

namespace Section

def size : Section → Nat
  | .sample => 1194
  | .panel _ => 3789

def advance : Section → Nat
  | .sample => 13
  | .panel _ => 19

def word : Section → Nat → Nat
  | .sample => Phase.body true
  | .panel a => Unary.body a

def On (a : Section) (x : Row) (j : Int) (p : Nat) :=
  Strip x (j-↑a.size) a.size (a.word p)

def legal (a : Section) (s : State) : Bool := match a with
  | .sample => true
  | .panel _ => decide (s≠State.low)

def dest (a : Section) (s : State) := match a with
  | .sample => s.next true
  | .panel q => Unary.dest q (decide (s=State.high))

def cost (a : Section) (s : State) := match a with
  | .sample => s.cost true
  | .panel q => Unary.duration q (decide (s=State.high))

variable {a : Section} {x : Row} {j : Int} {p q t : Nat} {s : State}

theorem On.west (h : a.On x j p) : Border x (j-↑a.size) (p+a.advance) := by
  cases a with
  | sample => exact Read.west h
  | panel b => exact Panel.west h

theorem On.rephase (h : a.On x j p) (l : p%34=q%34) : a.On x j q := by
  cases a <;> simp only [On,word,Phase.body,Unary.body,l] at h ⊢ <;> exact h

theorem On.next (h : a.On (frame x t) j p) (e : Border (frame x t) j p) :
    a.On (frame x (t+1)) j (p+1) := by
  cases a with
  | sample => exact Read.next h e
  | panel b => exact Panel.next h e

theorem On.wait (h : a.On x j p) (e : ∀i<t, Border (frame x i) j (p+i)) :
    a.On (frame x t) j (p+t) := by
  induction t with
  | zero => rw [Ruler.origin];exact h
  | succ t ih => exact (ih (fun i l => e i (by omega))).next (e t (by omega))

theorem travel (h : a.On x j s.phase) (r : s.On x j) (l : a.legal s=true) :
    Arrival x (j-↑a.size) (s.phase+a.advance) (a.dest s) (a.cost s) := by
  cases a with
  | sample =>
    obtain ⟨z,e⟩ := route (b:=true) r h (Phase.verified s true)
    exact ⟨e,z,s.cycle true⟩
  | panel b =>
    have e : s=Tap.out (decide (s=State.high)) := by cases s <;> simp [legal] at l <;> rfl
    have g : ∀ d, Panel x j (Tap.out d).phase b → (Tap.out d).On x j →
        Arrival x (j-3789) ((Tap.out d).phase+19) (Unary.dest b d) (Unary.duration b d) := by
      intro d y u
      obtain ⟨z,q⟩ := y.travel u Unary.certified
      exact ⟨q,z,(Unary.duration_ok b d).1⟩
    have k := g (decide (s=State.high))
    rw [←e] at k
    exact k h r

theorem pass (h : a.On x j p) (r : Arrival x j p s t) (l : a.legal s=true) :
    Arrival x (j-↑a.size) (p+a.advance) (a.dest s) (t+a.cost s) := by
  have w := (h.wait r.1).rephase r.2.2
  obtain ⟨g,k,z⟩ := travel w r.2.1 l
  have u := r.2.2
  rw [←Ruler.add] at k
  refine ⟨fun i q => ?_,k,by omega⟩
  by_cases b : i<t
  · have d := h.wait (t:=i) (fun n e => r.1 n (by omega))
    exact d.west.rephase (by omega)
  have d := g (i-t) (by omega)
  rw [←Ruler.add,show t+(i-t)=i by omega] at d
  exact d.rephase (by omega)

end Section
end Rule30.HiddenFollow.Phase.Tally
