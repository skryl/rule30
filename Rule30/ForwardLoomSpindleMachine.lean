import Rule30.ForwardLoomSpindle

/-! Exact all-time alarm and periodic exteriors for common
programs. A test has no effect on the three stored records. -/
namespace Rule30.ForwardLoom.Spindle
open HiddenTile.Holly (Phase cost)
open HiddenTile.Holly.Home.Nine
open Bobbin (stride)

def key : Slots := ⟨false,true,false⟩
def Loop (f : Schedule) (u n : Nat) := 0<n ∧ ∀k,u≤k → f (k+n)=f k
def dates (f : Schedule) (s : Slots) (t : Nat) :=
  ∃k,t=stride*k+952 ∧ f k=.sense ∧ eval f s k=key

variable {x : Row} {f : Schedule} {s : Slots} {n u : Nat}

theorem Loop.repeats (a : Loop f u n) : Repeats (feed f) (7*u) (7*n) := by
  refine ⟨by have := a.1;omega,fun k l => ?_⟩
  rw [feed,feed,show (k+7*n)/7=k/7+n by omega,a.2 _ (by omega),show (k+7*n)%7=k%7 by omega]

theorem Loop.shared (a : Loop f u n) :
    ∃e : Encoding,∀s : Slots,At (e.row (List.replicate (code s).val false)) f 0 s := by
  obtain ⟨w,b,q,_,g⟩ := recurring a.repeats
  refine ⟨install (feed f) w b q,fun s => ?_⟩
  have z := g (List.replicate (code s).val false)
  rwa [reads] at z

theorem quiet (f : Schedule) (l : n%7≠0) : cost (feed f n).pre<5 := by
  have h (o : Action) : ∀j : Fin 7,j.val≠0 → cost (wire o j.val).pre<5 := by
    cases o <;> decide +kernel
  exact h _ ⟨n%7,by omega⟩ l

theorem listening (o : Action) (s : Slots) :
    active (wire o 0) (code s) ↔ o=.sense ∧ s=key := by
  rcases s with ⟨a,b,c⟩
  cases o <;> cases a <;> cases b <;> cases c <;> decide +kernel

theorem selected (f : Schedule) (s : Slots) (k : Nat) :
    active (feed f (7*k)) (state (feed f) 0 (code s) (7*k)) ↔
      f k=.sense ∧ eval f s k=key := by
  rw [computed,feed,show 7*k/7=k by omega,show 7*k%7=0 by omega,listening]

theorem At.alarm (g : At x f 0 s) (t : Nat) :
    (found x t ↔ dates f s t) ∧ (detector.fires (run x t) ↔ dates f s t) := by
  rw [Aligned.decode g,Aligned.detect g,and_self]
  constructor
  · rintro ⟨m,rfl,a⟩
    have z : m%7=0 := Decidable.byContradiction fun e => (Nat.ne_of_lt (quiet f e)) a.1
    have e : m=7*(m/7) := by omega
    refine ⟨m/7,by unfold anchor period stride;omega,?_⟩
    rwa [e,selected] at a
  rintro ⟨k,rfl,h⟩
  exact ⟨7*k,by unfold anchor period stride;omega,(selected _ _ _).mpr h⟩

theorem At.intrinsic (g : At x f 0 s) (t : Nat) :
    detector.fires (run x t) ↔
      ∃k,t=stride*k+952 ∧ f k=.sense ∧ Spindle.read (run x (stride*k))=key := by
  simp only [(g.alarm t).2,dates,fun k => (g.after k).read]

theorem At.quiet (g : At x f 0 s) (h : ∀k,f k≠.sense) (t : Nat) :
    ¬found x t ∧ ¬detector.fires (run x t) := by
  rw [(g.alarm t).1,(g.alarm t).2,and_self]
  rintro ⟨k,_,q,_⟩
  exact h _ q

end Rule30.ForwardLoom.Spindle
