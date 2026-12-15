import Rule30.CompassGrowthCounterSwitchInput

/-!
The source and physical wire after a PC intervention. The register
schedule is unchanged on both branches. Neither of the two possible
incoming bits needs to have been reachable from the original PC.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch
open Stop (detector)

variable {k : Nat} (p : Program k) (m : Money) (t : Nat) (v : Bool)

def onward (i : Nat) :=
  iterateSource (Two.step (machine p)) (candidate p m t v) (i-t)

def suffix := commands (stream p m) t (count k m-t)
def focus (k : Nat) (m : Money) := 8*count k m

def Seen {k : Nat} (m : Money) (t : Nat) (z : Row) (i : Nat) : Bool :=
  run z (i-t) (site (count k m) i)

structure Cut (z : Row) : Prop where
  live : Ready z (focus k m) (suffix p m t)
  placed : Seen (k:=k) m t z t=v
  early : t≤endCycle k m

theorem through : endCycle k m≤count k m := by
  unfold count
  rw [end_eq]
  omega

theorem onward_step {i : Nat} (h : t≤i) :
    onward p m t v (i+1)=Two.step (machine p) (onward p m t v i) := by
  rw [onward,show i+1-t=i-t+1 by omega,Stop.successor]
  rfl

theorem onward_fixed {i j : Nat} (h : t≤i) (l : i≤j)
    (g : (onward p m t v i).pc=none) : (onward p m t v j).pc=none := by
  induction j with
  | zero => rw [show 0=i by omega];exact g
  | succ j ih =>
    by_cases e : j+1=i
    · rw [e];exact g
    have f := ih (by omega)
    rw [onward_step _ _ _ _ (by omega),Two.step,f,machine]
    exact f

namespace Cut
variable {p m t v} {z : Row} (w : Cut p m t v z)
include w

theorem ready {i : Nat} (l : t≤i) (h : i≤count k m) :
    Ready (run z (i-t)) (focus k m) (suffix p m i) := by
  induction i with
  | zero =>
    have e : t=0 := by omega
    rw [show (0:Nat)=t by omega,Nat.sub_self]
    exact w.live
  | succ i ih =>
    by_cases e : i+1=t
    · rw [e,Nat.sub_self];exact w.live
    have f := ih (by omega) (by omega)
    rw [suffix,show count k m-i=count k m-(i+1)+1 by omega,commands] at f
    rw [show i+1-t=i-t+1 by omega,run_add]
    exact f.next

theorem gate {i : Nat} (l : t≤i) (h : i<count k m) :
    Seen (k:=k) m t z (i+1)=transition p m i (Seen (k:=k) m t z i) := by
  have a := w.ready l (Nat.le_of_lt h)
  rw [suffix,show count k m-i=count k m-(i+1)+1 by omega,commands] at a
  have e := a.written
  rw [value,value,shift,focus,position _ _ h,←run_add,
    show site (count k m) (i+1)=site (count k m) i-1 by unfold site;omega,
    Int.sub_add_cancel] at e
  rw [Seen,show i+1-t=i-t+1 by omega,
    show site (count k m) (i+1)=site (count k m) i-1 by unfold site;omega,e]
  exact driven _ _

theorem event :
    detector.eventually z ↔ Seen (k:=k) m t z (count k m)=false := by
  have d : 8*(suffix p m t).length≤focus k m := by rw [suffix,length,focus];omega
  rw [w.live.event d,←w.live.flow.2,suffix,length,Seen,
    show site (count k m) (count k m)=Queue.Flare.terminal (focus k m) by
      unfold site Queue.Flare.terminal Queue.Flare.gate focus;omega]

theorem matchesAt {i : Nat} (l : t≤i) (h : i≤count k m) :
    let c := onward p m t v i
    (c.pc≠none → c=candidate p m i (Seen (k:=k) m t z i)) ∧
      (c.pc=none → amount p m i=0 ∧ Seen (k:=k) m t z i=false) := by
  have a :
      (onward p m t v t).pc≠none ∧ onward p m t v t=candidate p m t (Seen (k:=k) m t z t) := by
    rw [onward,Nat.sub_self,iterateSource,w.placed]
    exact ⟨by simp [candidate],rfl⟩
  dsimp only
  induction i with
  | zero =>
    rw [show (0:Nat)=t by omega]
    exact ⟨fun _ => a.2,fun g => False.elim (a.1 g)⟩
  | succ i ih =>
    by_cases u : i+1=t
    · rw [u];exact ⟨fun _ => a.2,fun g => False.elim (a.1 g)⟩
    obtain ⟨f,g⟩ := ih (by omega) (by omega)
    have r : t≤i := by omega
    have d := decreasing p m i
    by_cases b : (onward p m t v i).pc=none
    · have q := onward_fixed p m t v r (Nat.le_succ _) b
      obtain ⟨e,c⟩ := g b
      exact ⟨fun y => False.elim (y q),fun _ =>
        ⟨by omega,by rw [w.gate r h,c,retention p m i e]⟩⟩
    rw [onward_step _ _ _ _ r,f b,progress,w.gate r h]
    split
    · rename_i rel
      obtain ⟨_,e,c⟩ := (released p m i _).mp rel
      exact ⟨fun y => False.elim (y rfl),fun _ =>
        ⟨by omega,by rw [c,retention p m i e]⟩⟩
    exact ⟨fun _ => rfl,fun y => by cases y⟩

end Cut
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch
