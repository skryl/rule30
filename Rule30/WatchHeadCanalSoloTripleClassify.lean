import Rule30.WatchHeadCanalSoloTripleBuild

/-! Exact classification. An arbitrary detector on the entire
western history and a stationary 137-tick alarm have the same set
of truth functions, allowing room for the circuit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Triple
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll)
open Packet (agree)

def possible (m : Nat) := allowed false m || allowed true m
def Free (j : Int) (m : Nat) := ∃x : Row,∃g : Row → Prop,West j g ∧ Computes x j m g

theorem freeBound {j : Int} {m : Nat} (h : Free j m) : possible m=true := by
  obtain ⟨x,g,w,q⟩ := h
  have a := necessary w q
  rw [possible,Bool.or_eq_true]
  cases v : x (j-1) <;> rw [v] at a
  · exact .inl a
  exact .inr a

theorem localClock {m : Nat} (u : m<256) {j : Int} (l : 205≤j) :
    (∃x : Row,Computes x j m Alarm) ↔ possible m=true := by
  constructor
  · rintro ⟨x,g⟩
    exact freeBound (j:=j) ⟨x,Alarm,westClock (by omega),g⟩
  intro g
  rw [possible,Bool.or_eq_true] at g
  rcases g with e|e
  · obtain ⟨x,_,h⟩ := (fixed false u j l).2 e
    exact ⟨x,h⟩
  obtain ⟨x,_,h⟩ := (fixed true u j l).2 e
  exact ⟨x,h⟩

theorem universalBound {m : Nat} (u : m<256) (j : Int) :
    Free j m ↔ possible m=true := by
  refine ⟨freeBound,fun e => ?_⟩
  obtain ⟨x,q⟩ := (localClock u (j:=205) (by decide)).2 e
  let tr (r : Row) : Row := fun i => r (i-205+j)
  have eq (r : Row) (t : Nat) (i : Int) : run (tr r) t i=run r t (i-205+j) := by
    induction t generalizing i with
    | zero => rfl
    | succ t ih =>
      rw [run,run,Rule30.step,Rule30.step,ih,ih,ih];congr 2 <;> omega
  refine ⟨fun i => x (i-j+205),fun r => Alarm (tr r),?_,?_⟩
  · intro a b h
    apply westClock (j:=205) (by decide)
    intro t i hi
    rw [eq,eq];exact h t _ (by omega)
  intro a h
  have v : Same (tr a) x 205 := by
    intro i hi
    unfold tr
    rw [h _ (by omega)]
    change x (i-205+j-j+205)=x i
    rw [show i-205+j-j+205=i by omega]
  have f := q _ v
  rw [show code (tr a) 205=code a j by
    unfold code tr
    rw [show 205-205+j=j by omega,show 205+1-205+j=j+1 by omega,
      show 205+2-205+j=j+2 by omega]] at f
  exact f

theorem counts :
    ((List.range 256).filter (allowed false)).length=16 ∧
    ((List.range 256).filter (allowed true)).length=16 ∧
    ((List.range 256).filter possible).length=24 := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Triple
