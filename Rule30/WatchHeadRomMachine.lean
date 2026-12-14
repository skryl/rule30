import Rule30.WatchHeadRomEvent

/-!
For each four-entry cyclic tag program the source word and all
four arbitrary appendants are installed in a finite patch. The
archive travels on the same row as the timing register. A mark
needs only two neighboring physical cells at a launch.
-/
namespace Rule30.HeadRom
open Rotor.Front.Pair.Compass.Pulse (Word)
open HeadPilot (q)
open Plan (Target)
open CTS (Config initial halted next)

def rules (p : Target) (j : Nat) :=
  p.prog.rules ⟨j%p.prog.size,Nat.mod_lt _ p.prog.positive⟩

def board (p : Target) (u : Word) := program ⟨rules p,u⟩ p.mark.val

def encoding (p : Target) : Encoding where
  left := Watched.code.right
  right := background
  start := fun u => HeadPilot.origin (launch 0 u)
  data := fun u => patch (board p u) (launch 0 u)

def State {p : Target} (u : Word) (c : Config p.prog) (x : Row) : Prop :=
  ∃ j,c.phase.val=j%4 ∧ x=state ⟨rules p,u⟩ p.mark.val j c.tape

theorem input (p : Target) (u : Word) : (encoding p).row u=live (board p u) (launch 0 u) :=
  by
    have e := encoded (board p u) (launch 0) u
    funext i
    have z := congrFun e i
    rw [Encoding.row] at z ⊢
    exact z

theorem init (p : Target) (u : Word) :
    State (p:=p) u (initial p.prog u) ((encoding p).row u) := ⟨0,rfl,input p u⟩

theorem disjoint (p : Target) {u v : Word} {s t : Nat} {k : Int}
    (h : ∀ i,run ((encoding p).row u) s i=run ((encoding p).row v) t (i+k)) :
    u=v ∧ s=t ∧ k=0 := by
  have e (i : Int) :
      Ruler.frame (seed (board p u)) (32*launch 0 u+1+s) i=
        Ruler.frame (seed (board p v)) (32*launch 0 v+1+t) (i+(↑s+k-↑t)) := by
    have f := h (i+↑s)
    rw [input,input,live,live] at f
    rw [Ruler.add _ _ s,Ruler.add _ _ t]
    unfold Ruler.frame at f ⊢
    rw [show i+((s:Int)+k-↑t)+↑t=i+↑s+k by omega]
    exact f
  obtain ⟨a,b,rfl⟩ := separate (rules p) p.mark.val (u:=u) (v:=v) e
  exact ⟨rfl,by omega,by omega⟩

theorem controls {p : Target} {u : Word} {c : Config p.prog} {x : Row}
    (h : State (p:=p) u c x) :
    (x 12=true ↔ halted c) ∧ (read x 0=true ↔ p.marked c) ∧
      (x 202=true ↔ c.tape.head?=some true) := by
  obtain ⟨j,g,rfl⟩ := h
  have a := wires (board p u) j c.tape
  rw [alarm,decide_eq_true_iff,Plan.Target.marked,Fin.ext_iff,g]
  refine ⟨?_,and_comm,?_⟩
  · rw [state,empty,halted]
    simp
  change (signals (row (board p u) j c.tape)).2.2=true ↔ _
  rw [a];simp

theorem available {p : Target} {u : Word} {c : Config p.prog} {x : Row}
    (h : State (p:=p) u c x) (a : ¬halted c) : ∃ t,Event x t := by
  obtain ⟨j,_,rfl⟩ := h
  cases z : c.tape with
  | nil => exact False.elim (a z)
  | cons b w => exact ⟨_,(issued ..).mpr rfl⟩

theorem nextState {p : Target} (n : p.prog.size=4) {u : Word} {c : Config p.prog} {x : Row}
    (h : State (p:=p) u c x) {t : Nat} (a : Event x t) :
    State (p:=p) u (next c) (q.after x t) := by
  obtain ⟨j,g,rfl⟩ := h
  cases c with
  | mk i w =>
    dsimp only at g a ⊢
    cases w with
    | nil =>
      have z := (progress a).2
      rw [state,empty] at z
      contradiction
    | cons b w =>
      have e : rules p (j%4)=p.prog.rules i := by
        rw [rules]
        apply congrArg p.prog.rules
        apply Fin.ext
        dsimp only
        rw [←g,Nat.mod_eq_of_lt i.isLt]
      rw [issued] at a
      rw [a,transition]
      refine ⟨j+1,?_,?_⟩
      · change (i.val+1)%p.prog.size=(j+1)%4
        rw [g,n,Nat.mod_add_mod]
      cases b <;> simp [next,emit,e]

end Rule30.HeadRom
