import Rule30.QuickStopFlagsFifth

/-! Just before a possible break, the two physical rows for a
changed flag differ at exactly one site. This also exchanges
the complete site-5 histories, including all earlier ticks and
every later decision. -/
namespace Rule30.Quick.Stop.Flags
open Rotor.Front.Pair.Compass.Queue.Flare
open Grove (base)

def Switch (w v : Tape) (i : Nat) :=
  bit w i≠bit v i ∧ ∀ j,j≠i → bit w j=bit v j

def editAt (d i : Nat) := 22*(base d+i)+18

def edited (d : Nat) (w : Tape) (i t : Nat) :=
  if t<editAt d i then run (start d w) t
  else run (flip (run (start d w) (editAt d i))) (t-editAt d i)

variable {w v : Tape} {i : Nat}

theorem Switch.symmetric (g : Switch w v i) : Switch v w i :=
  ⟨Ne.symm g.1,fun j h => (g.2 j h).symm⟩

private theorem copy (g : Switch w v i) (d k : Nat) (a : k≠trial d i)
    (y : line d w k=true) : line d v k=true := by
  obtain ⟨j,_,rfl⟩ := (selected _ _ _).mp y
  rw [origin,←g.2 j (by intro e;apply a;rw [e]),←origin d w]
  exact y

theorem Switch.twin (g : Switch w v i) (d : Nat) :
    Twin (line d w) (line d v) (trial d i) := by
  refine ⟨by rw [origin,origin];exact g.1,?_⟩
  intro k a
  exact Bool.eq_iff_iff.mpr ⟨copy g d k a,copy g.symmetric d k a⟩

theorem data (d : Nat) (w v : Tape) (j : Int) (l : 0<j) : start d w j=start d v j := by
  by_cases a : j≤35
  · obtain ⟨k,rfl⟩ : ∃ k : Nat,j=1+↑k := ⟨(j-1).toNat,by omega⟩
    rw [start,start,Plan.board,Plan.board,if_pos a,if_pos a,Stop.initial,Stop.initial,
      Decade.east,Decade.east]
  rw [start,start,Plan.eastern _ j (by omega),Plan.eastern _ j (by omega)]
  rfl

theorem Switch.exchange (g : Switch w v i) (d : Nat) :
    flip (run (start d w) (editAt d i))=run (start d v) (editAt d i) := by
  rw [show editAt d i=11*trial d i+7 by unfold editAt trial;omega]
  exact (g.twin d).exchange (active d w) (active d v) (data d w v)

theorem Switch.future (g : Switch w v i) (d : Nat) (t : Nat) (u : editAt d i≤t) :
    edited d w i t=run (start d v) t := by
  rw [edited,if_neg (by omega),g.exchange,←run_add,Nat.add_sub_of_le u]

theorem Switch.earlier (g : Switch w v i) (d t : Nat) (l : t≤editAt d i) :
    run (start d w) t 5=run (start d v) t 5 := by
  have a := (g.twin d).front (active d w) (active d v) (data d w v)
  have e : editAt d i=11*trial d i+7 := by unfold editAt trial;omega
  by_cases h : t≤11*trial d i+3
  · exact a t h 5 (by decide)
  let m := 11*trial d i+3
  have r : t=m+(t-m) := by unfold m;omega
  have q : t-m≤4 := by unfold m;omega
  rw [r,run_add (start d w) m,run_add (start d v) m]
  exact light_cone (fun j z _ => a m (Nat.le_refl _) j (by omega))

theorem Switch.history (g : Switch w v i) (d t : Nat) :
    edited d w i t 5=run (start d v) t 5 := by
  by_cases h : editAt d i≤t
  · rw [g.future _ _ h]
  rw [edited,if_pos (by omega)]
  exact g.earlier _ _ (by omega)

theorem Switch.veto (g : Switch w v i) (d : Nat) (f : Leading w i)
    (off : ∀ j : Nat,v[j]?≠some true) :
    missAt d i=editAt d i+1 ∧
    (∀ t<missAt d i,run (start d w) t 5=Fifth.idle t) ∧
    Fifth.loss (start d w) (missAt d i) ∧
    ∀ t,edited d w i t 5=Fifth.idle t := by
  have y := signal f d
  exact ⟨rfl,y.1,y.2.1,fun t => (g.history d t).trans (running _ off _)⟩

theorem Switch.later (g : Switch w v i) (d : Nat) {j : Nat} (f : Leading v j) :
    let t := missAt d j
    (∀ u<t,edited d w i u 5=Fifth.idle u) ∧
    edited d w i (t-11) 5=true ∧ edited d w i t 5=false ∧
    ∀ u,t≤u → ∃ a,a<21 ∧ edited d w i (u+a) 5≠edited d w i (u+a+11) 5 := by
  have y := signal f d
  refine ⟨fun u l => (g.history d u).trans (y.1 u l),
    (g.history d _).trans y.2.1.2.1,(g.history d _).trans y.2.1.2.2,?_⟩
  intro u l
  obtain ⟨a,e,z⟩ := y.2.2.2.2 u l
  exact ⟨a,e,by rw [g.history,g.history];exact z⟩

end Rule30.Quick.Stop.Flags
