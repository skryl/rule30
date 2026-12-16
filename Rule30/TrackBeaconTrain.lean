import Rule30.TrackBeaconReport

/-! A burst comprises exactly four real zero-head commands followed
by the empty visit. All five observations use one physical ray. -/
namespace Rule30.TrackBeacon
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Ruler (frame)
set_option Elab.async false

variable {q : Clock} {P w Q Q' : Word} {k K t n t' n' : Nat}

theorem time_ge {x : Row} (v : Visit q x k t Q n) : k≤t := by
  induction v with
  | start => exact Nat.le_refl _
  | @next k t Q n _ _ ih =>
    have := progress q (frame x t) k Q n
    omega

theorem ordered (v : Visit q (board q P w) k t Q n)
    (u : Visit q (board q P w) K t' Q' n') (e : k<K) : t<t' := by
  induction u with
  | start => omega
  | @next K t' Q' n' prev _ ih =>
    have := progress q (frame (board q P w) t') K Q' n'
    rcases Nat.eq_or_lt_of_le (show k≤K by omega) with a|a
    · subst K
      have h := (unique v prev).1
      omega
    have := ih a
    omega

def Train (q : Clock) (x : Row) (K : Nat) : Prop :=
  8≤K ∧
  (∀k,(∃t Q n,Visit q x k t Q n) ↔ k≤K) ∧
  (∀k t Q n,Visit q x k t Q n → k+4<K → ∀i,i≤4 → frame x t (pin q k i)=true) ∧
  (∀i,i≤4 → ∃t Q n,Visit q x (K-i) t Q n ∧
    mark q (frame x t) (K-i) i=true ∧ frame x t (q.tap (3*K+1))=false)

theorem train (q : Clock) (e : w≠[]) (g : Last P w K) : Train q (board q P w) K := by
  refine ⟨enough e g,?_,fun _ _ _ _ => earlier g,?_⟩
  · intro j
    constructor
    · rintro ⟨t,Q,n,v⟩
      exact (before g).mp (launch v).1
    intro h
    obtain ⟨t,n,v⟩ := reaches (q:=q) ((before g).mpr h)
    exact ⟨t,P,n,v⟩
  intro i hi
  obtain ⟨t,n,a,b,c⟩ := send e g q hi
  exact ⟨t,P,n,a,b,c⟩

theorem present (q : Clock) (P : Word) (e : w≠[]) :
    (∃K,Train q (board q P w) K) ↔
      Halts CTS.next CTS.halted (CTS.initial (Shape.table P) (Weave.input w)) := by
  constructor
  · rintro ⟨K,h⟩
    obtain ⟨t,Q,n,v,z,_⟩ := h.2.2.2 4 (by decide)
    exact (report q P e (by decide : 4≤4)).mp ⟨K-4,t,Q,n,v,z⟩
  intro h
  obtain ⟨K,g⟩ := (stops P w).mp h
  exact ⟨K,train q e g⟩

theorem endless (q : Clock) (P w : Word)
    (h : ¬Halts CTS.next CTS.halted (CTS.initial (Shape.table P) (Weave.input w))) :
    (∀k,∃t n,Visit q (board q P w) k t P n) ∧
    (∀k t Q n, Visit q (board q P w) k t Q n → ∀i,i≤4 →
      frame (board q P w) t (pin q k i)=true) := by
  constructor
  · exact fun k => reaches (fun j _ f => h ⟨j,f⟩)
  intro k t Q n v i hi
  have a : ¬clear q (frame (board q P w) t) k=false :=
    fun e => h ⟨k+4,(later v).mp e⟩
  rw [Bool.not_eq_false,clear,List.all_eq_true] at a
  exact a i (List.mem_range.mpr (by omega))

theorem length_bound (v : Visit q (board q P w) k t Q n) {i : Nat} (h : i≤4)
    (g : mark q (frame (board q P w) t) k i=true) : 8*w.length≤t+i := by
  have d := (exactAt v h).mp g
  have a := pace P w 0 (k+i)
  rw [Nat.zero_add,d.2,List.length_nil,first,Weave.length] at a
  have := time_ge v
  omega

end Rule30.TrackBeacon
