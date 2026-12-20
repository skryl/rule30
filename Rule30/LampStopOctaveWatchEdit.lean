import Rule30.LampStopOctaveWatchSplit

/-!
An intervention after any unary command changes the sign of that
command's timing charge and the input to all subsequent commands.
The count already accumulated by earlier commands is retained.
-/
namespace Rule30.LampStop.Octave.Watch
open HiddenFollow.Phase
open HiddenTile.Relay (put)
open Wander (time value)
open Lookup (dispatch elapsed)

variable {x : Row} {d b : Bool} {P n : Nat} {u v : List Unary.Op}

def Trial (x : Row) (P n t k : Nat) :=
  (detector.eventually x ↔ 0<k) ∧ (0<k → first x (stamp P n k-t))

theorem altered (h : Pending x (contact (origin P n) d (beginAt P u (lit b)))
    (last P n-instant d (beginAt P u (lit b))) (future n v) b)
    (e : n=u.length+(v.length+1)) :
    Trial x P n (instant d (beginAt P u (lit b))) (revised d u b v) := by
  have r : value d (beginAt P u (lit b))=b := by
    rw [(current P d u (lit b)).2.2]
    cases b <;> rfl
  have q : (u++lit b::v).length=n := by rw [List.length_append,List.length_cons,e]
  by_cases m : revised d u b v=0
  · have z := low P d (u++lit b::v) (by rw [updated,m])
    rw [q,split_layout,←e] at z
    have f := (remaining z.1 z.2 r).1
    obtain ⟨w,y⟩ := weight_start
    rw [future,y,List.cons_append,List.cons_append] at f h
    constructor
    · exact iff_of_false (fun a => h.none f a.choose a.choose_spec) (by omega)
    exact fun _ => by omega
  have l : 0<revised d u b v := by omega
  have a := limit d (u++lit b::v)
  rw [updated,q] at a
  have z := high P d (u++lit b::v)
  dsimp only at z
  rw [updated,q,split_route,←e] at z
  obtain ⟨f,s⟩ := remaining z.1 z.2 r
  obtain ⟨w,y⟩ := ahead_split v l a
  rw [y] at h
  obtain ⟨g,p⟩ := weight_start
  rw [ahead,p,List.cons_append,List.cons_append] at h f s
  have j := h.first f
  rw [Trial,←s,Nat.add_sub_cancel_left]
  exact ⟨iff_of_true ⟨_,j.1⟩ l,fun _ => j⟩

theorem cause (a : Unary.Op) (h : Ready x (origin P n) (last P n) (layout P (u++a::v)) d)
    (e : n=u.length+(v.length+1)) :
    let t := instant d (beginAt P u a)
    let i := contact (origin P n) d (beginAt P u a)
    run x t i=a.apply (state d u) ∧
    ∀b, Trial (put (run x t) i b) P n t (revised d u b v) := by
  have g := pending a h e rfl
  refine ⟨g.raw,?_⟩
  intro b
  have w := g.set b
  obtain ⟨p,q⟩ := unchanged P d u a (lit b) (origin P n)
  have z := altered (P:=P) (d:=d) (u:=u) (b:=b) (v:=v) (n:=n)
    (x:=put (run x (instant d (beginAt P u a))) (contact (origin P n) d (beginAt P u a)) b)
    (by rw [q,p];exact w) e
  rwa [p] at z

theorem causal (i : Fin 8) (ops : List Op) (f : Fin 8 → Bool)
    (u : List Unary.Op) (a : Unary.Op) (v : List Unary.Op) :
    let d := f (execute ops i)
    let p := dispatch ops f
    let P := elapsed p
    let n := (u++a::v).length
    let t := instant d (beginAt P u a)
    let j := contact (origin P n) d (beginAt P u a)
    let y := run (board i p (u++a::v)) (P+t)
    y j=a.apply (state d u) ∧ ∀b,Trial (put y j b) P n t (revised d u b v) := by
  have e : execute (dispatch ops f) i=Lookup.pin (f (execute ops i)) := by
    rw [dispatch,execute_append,correct]
  have z := cause (u:=u) (v:=v) a (installed i _ _ e) (by rw [List.length_append,List.length_cons])
  dsimp only at z ⊢
  rw [run_add]
  exact z

end Rule30.LampStop.Octave.Watch
