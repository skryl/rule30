import Rule30.ForwardLoomSparkBell

/-! The receiver rejects every upper suffix once its own cell
is low. This holds even for a substituted row with no finite support
or original clock. The auxiliary inverse is used only in the proof. -/
namespace Rule30.ForwardLoom.Spark.Gate
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.Column.Heartbeat (pulse)
open Quick.Seven.Library.Steer.Back (repair restore)

variable {x y : Row} {t : Nat}

private theorem cone {a b : Row} {r : Int} (e : ∀i≤r,a i=b i)
    (u : Nat) (i : Int) (l : i+↑u≤r) : run a u i=run b u i := by
  induction u generalizing i with
  | zero => exact e _ (by omega)
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

private theorem preimage (h : Key.Open y (Focus.station t) true) (u : Nat) :
    ∃z,Gate z t ∧ run z t (probe t)=y (probe t) ∧ run z (t+u) 2=run y u 2 := by
  let r := probe t+↑u+2
  let b : Row := fun i => if i≤r then y i else run y t i
  have a : ∀i≤r,b i=y i := fun i l => if_pos l
  have q := (restore (x:=y) (y:=b) (r:=r) (t:=t) (fun i l => if_neg (by omega))).1
  have s : 2+↑u≤r := by unfold r;rw [geometry];omega
  refine ⟨repair y t r b,?_,?_,?_⟩
  · rw [Gate,q]
    exact Key.preserved h (fun i l => a i (by unfold r probe;omega))
  · rw [q,a _ (by unfold r;omega)]
  rw [run_add,q,cone a u _ s]

theorem reject (h : Key.Open y (Focus.station t) true) (e : y (probe t)=false) :
    ¬rings y ∧ ∀u,run y u 2=pulse (t+u) := by
  refine ⟨fun a => Bool.false_ne_true (e.symm.trans ((Key.atRest h).mp a)),?_⟩
  intro u
  obtain ⟨z,g,v,q⟩ := preimage h u
  exact q.symm.trans ((g.stable (v.trans e)).2.1 _)

theorem output (h : Key.Open y (Focus.station t) true) :
    (∀u,t+u<miss t → run y u 2=pulse (t+u)) ∧
    run y (miss t-t) 2=(!(y (probe t))) := by
  constructor
  · intro u l
    obtain ⟨z,g,_,q⟩ := preimage h u
    exact q.symm.trans (g.prior l)
  obtain ⟨z,g,v,q⟩ := preimage h (miss t-t)
  rw [←q,Nat.add_sub_of_le (by unfold miss;omega),g.lostBeat.2,v]

def patched (x y : Row) (t u : Nat) := if u<t then run x u else run y (u-t)

theorem suppress (h : Gate x t) (b : ∀i<probe t,y i=run x t i) (e : y (probe t)=false) :
    ¬rings y ∧ ∀u,patched x y t u 2=pulse u := by
  obtain ⟨p,q⟩ := reject (Key.preserved h b) e
  refine ⟨p,?_⟩
  intro u
  unfold patched
  split
  · exact h.prior (by unfold miss;omega)
  rw [q,Nat.add_sub_of_le (by omega)]

theorem veto (h : Gate x t) (e : run x t (probe t)=true) :
    let y := Copy.flip (run x t) (probe t)
    ¬rings y ∧ ∀u,patched x y t u 2=pulse u := by
  apply h.suppress
  · intro i l;rw [Copy.flip,if_neg (by omega)]
  rw [Copy.flip,if_pos rfl,e];rfl

end Rule30.ForwardLoom.Spark.Gate
