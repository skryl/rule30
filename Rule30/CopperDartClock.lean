import Rule30.CopperDartGate

/-! An ordinary prehistory longer than the collision is allowed. One fixed pair
or one column sees a first report and remains silent on every quiet assignment. -/
namespace Rule30.Copper.Dart
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Duo (active negative)
open Repetition
variable {x : Row} {d : Int} {n T g p : Nat} {a b : Bool}

theorem earlier (h : Lower (run x T) d p) (l : T<n) :
    Before x (d-41*↑n) T (p+n) := by
  induction T generalizing d n with
  | zero => exact ⟨_,Coupler.downstream h _,rfl,by omega⟩
  | succ T ih =>
    have q : Lower (run x T) (d-41) p := retreat h
    obtain ⟨r,e,k,z⟩ := ih (n:=n-1) q (by omega)
    rw [show d-41-41*↑(n-1:Nat)=d-41*↑n by omega] at e z
    refine ⟨r,e,by omega,?_⟩
    intro t ht
    rcases Nat.eq_or_lt_of_le (show t≤T by omega) with rfl|b
    · rw [show d-41*↑n=d-41-41*↑(n-2+1:Nat) by omega]
      exact q.far _
    exact z t b

theorem arrival (h : Ready (run x T) d g a b) (q : 0<g) (l : T<n) (e : active a b) :
    let s := d-41*↑n
    let t := T+(latency g+129*n)
    First x s t ∧ Queue.Tower.Sentry.Canal.Pulse (run x t) s ∧ Broken (run x) s (t+1) := by
  dsimp only
  obtain ⟨r,m,f,z⟩ := earlier (station h q) l
  obtain ⟨u,w⟩ := send h q e
  obtain ⟨k,v⟩ := deliver u w n
  have t : First x (d-41*↑n) (T+(latency g+129*n)) := by
    refine ⟨by rw [run_add];exact k.1,?_⟩
    intro i s
    by_cases a : i<T
    · exact z _ a
    rw [show i=T+(i-T) by omega,run_add]
    exact k.2 _ (by omega)
  rw [←run_add] at v
  exact ⟨t,v,Coupler.missing m t v (by unfold latency;split <;> omega)
    (by unfold latency;split <;> omega)⟩

theorem quiet (h : Ready (run x T) d g true true) (q : 0<g) (l : T<n) :
    (∀t,¬hit (run x t) (d-41*↑n)) ∧ ¬Failed (run x) (d-41*↑n) := by
  obtain ⟨r,m,_,z⟩ := earlier (station h q) l
  have s (t : Nat) : ¬hit (run x t) (d-41*↑n) := by
    by_cases u : t<T
    · exact z _ u
    rw [show t=T+(t-T) by omega,run_add]
    exact locked h q n _
  refine ⟨s,?_⟩
  have v (t : Nat) := (Coupler.rhythm m t (fun j _ => s j)).current
  rintro ⟨i,e⟩
  apply e
  rw [v,v,Queue.Tower.Sentry.Canal.clock,Queue.Tower.Sentry.Canal.clock,show (r+(i+13))%13=(r+i)%13 by omega]

theorem verdict (h : Ready (run x T) d g a b) (q : 0<g) (l : T<n) :
    let s := d-41*↑n
    ((∃ t, hit (run x t) s) ↔ active a b) ∧ (Failed (run x) s ↔ active a b) := by
  by_cases e : active a b
  · have u := arrival h q l e
    exact ⟨iff_of_true ⟨_,u.1.1⟩ e,iff_of_true u.2.2.fails e⟩
  obtain ⟨rfl,rfl⟩ := negative e
  have u := quiet h q l
  exact ⟨iff_of_false (fun ⟨_,t⟩ => u.1 _ t) e,iff_of_false u.2 e⟩

end Rule30.Copper.Dart
