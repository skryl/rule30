import Rule30.DoubleRelayBobbinTrackOriginCode

/-! The two boundary slopes separate raw installations on every common path and normalized installations in the laboratory or eastern frame. Complete rows aligned after release can still coincide on a west-moving ray. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Origin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
set_option Elab.async false

variable {p : CTS.Program} {u v : Word} {s t : Nat} {d : Int}

theorem injective (h : Queue.stamp p u=Queue.stamp p v) : u=v := by
  rw [←recovered p u,h,recovered]

theorem aligned (e : ∀i,run (seed p u) s i=run (seed p v) t (i+d)) :
    s=t ∧ (Queue.stamp p u:Int)+d=↑(Queue.stamp p v) := by
  have l := west p v t
  have r := east p v t
  have a : Edge (run (seed p u) s) (↑(Queue.stamp p v)-↑t-d) := by
    constructor
    · rw [e,Int.sub_add_cancel]
      exact l.1
    intro i h
    rw [e]
    exact l.2 _ (by omega)
  have b : Tip (run (seed p u) s) (Queue.stop p+↑(Queue.stamp p v)+↑t-d) := by
    constructor
    · rw [e,Int.sub_add_cancel]
      exact r.1
    intro i h
    rw [e]
    exact r.2 _ (by omega)
  have := unique (west p u s) a
  have := Tip.unique (east p u s) b
  omega

/-- Even arbitrary moving origins on the same path cannot give the
same whole row at two distinct times or on two distinct inputs. -/
theorem separating (path : Nat → Int)
    (e : ∀i,run (seed p u) s (i+path s)=run (seed p v) t (i+path t)) :
    s=t ∧ u=v := by
  have h : ∀i,run (seed p u) s i=run (seed p v) t (i+(path t-path s)) := by
    intro i
    have x := e (i-path s)
    rwa [Int.sub_add_cancel,show i-path s+path t=i+(path t-path s) by omega] at x
  obtain ⟨rfl,b⟩ := aligned h
  exact ⟨rfl,injective (p:=p) (by omega)⟩

theorem ready_west (p : CTS.Program) (w : Word) (t : Nat) :
    Edge (run (ready p w) t) (-↑t) := by
  rw [ready,←run_add]
  rw [show -(↑t:Int)=↑(Queue.stamp p w)-↑(Queue.stamp p w+t:Nat) by omega]
  exact west ..

theorem ready_east (p : CTS.Program) (w : Word) (t : Nat) :
    Tip (run (ready p w) t) (Queue.stop p+2*↑(Queue.stamp p w)+↑t) := by
  rw [ready,←run_add]
  rw [show Queue.stop p+2*↑(Queue.stamp p w)+↑t=
    Queue.stop p+↑(Queue.stamp p w)+↑(Queue.stamp p w+t:Nat) by omega]
  exact east ..

/-- After independently normalizing both origins to their release,
a whole-row displacement must be exactly at westward velocity one. -/
theorem drift (e : ∀i,run (ready p u) s i=run (ready p v) t (i+d)) :
    (Queue.stamp p u)+s=Queue.stamp p v+t ∧ d=↑s-↑t := by
  simp only [ready,←run_add] at e
  obtain ⟨h,g⟩ := aligned e
  exact ⟨h,by omega⟩

theorem anchored (path : Nat → Int) (strict : ∀s t : Nat,s<t → path s+↑s<path t+↑t)
    (e : ∀i,run (ready p u) s (i+path s)=run (ready p v) t (i+path t)) :
    s=t ∧ u=v := by
  have h : ∀i,run (ready p u) s i=run (ready p v) t (i+(path t-path s)) := by
    intro i
    have x := e (i-path s)
    rwa [Int.sub_add_cancel,show i-path s+path t=i+(path t-path s) by omega] at x
  obtain ⟨l,b⟩ := drift h
  have r : s=t := by
    rcases Nat.lt_trichotomy s t with m|m|m
    · have := strict s t m;omega
    · exact m
    have := strict t s m;omega
  exact ⟨r,injective (p:=p) (by omega)⟩

theorem stationary (e : run (ready p u) s=run (ready p v) t) : s=t ∧ u=v :=
  anchored (fun _ => 0) (fun _ _ _ => by dsimp;omega) (fun i => by rw [e])

theorem moving (e : Ruler.frame (ready p u) s=Ruler.frame (ready p v) t) :
    s=t ∧ u=v :=
  anchored (fun i => ↑i) (fun _ _ _ => by dsimp;omega) (fun i => congrFun e i)

end Rule30.DoubleRelay.Bobbin.Track.Origin
