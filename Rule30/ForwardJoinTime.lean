import Rule30.ForwardJoinRun

/-!
Two clocks for checking replay logs only. A first overlap at
the tentative zero always carries zero. Otherwise the probes
coincide at the terminal search and the delay is at most one.
-/
namespace Rule30.ForwardJoin
open Rotor.Front.Pair.Compass
open Queue (data panel budget)
open CTS (Program)
open ForwardBounce (Desk level)
open ForwardRhythm (Read Hit Active End Track Edge point last unit)
open ForwardLocal (now total rate)
open ForwardWitness (walk)

variable {d n O : Nat} {p : Program} {x : Desk} {i : Int} {e : Hit} {z : Edge}

theorem arrival (v : Read d x i e) :
    now d x+walk x e=now d e.port.pose := by
  have h := v.1.2.count
  rw [now,walk,now,v.1.1]
  omega

theorem init (d : Nat) :
    (budget d 1:Int)+lead d (budget d 1)=site (budget d 1) 0 := by
  rw [(place d _ (Nat.le_refl _)).mpr rfl,site]
  omega

theorem near (h : Active p O true n [] x i) (g : Track p O n [] z)
    (v : Read (data p).length x i e) (l : e.port.pose.lag=z.port.pose.lag) :
    let d := (data p).length
    delta e=0 ∧ budget d O+(now d x+walk x e)=
      130*budget d (unit n)+z.port.pose.lag := by
  obtain ⟨_,r,_,_,m,_⟩ := h.drain
  obtain rfl := v.unique r
  constructor
  · have f := m.delay
    have a := g.placed.delay
    rw [show level n []=3*n by simp [level,Queue.limit]] at a
    simp only [ForwardEdge.index,ForwardLocal.lag,ForwardDuet.distance] at f a
    have b := (panel p).decreasing (show 3*n+1<3*n+2 by omega)
    have j := m.aligned.high.1
    simp only [ForwardEdge.index] at j
    have k : e.port.lower=false := by
      rw [m.side,ForwardLocal.left,ForwardDuet.distance,ForwardEdge.index]
      exact decide_eq_false (by dsimp only;omega)
    have s := ForwardLocal.located m.aligned (Nat.le_refl _)
    have u : e.port.pose.scene 0=false := by
      rw [m.scene,m.delay]
      rw [←m.side,k] at s
      have y {a p r q} (c : ForwardLocal.Locate a p r q false) : q 0=false := by
        generalize b : false=d at c
        induction c with
        | right j => exact j
        | left => contradiction
        | go _ _ _ ih => exact ih b
      have t := y s
      simpa only [ForwardLocal.contact,ForwardEdge.film,ForwardEdge.index,m.date] using t
    simp [delta,u]
  dsimp only
  rw [arrival v,total,m.date,l]
  have a : point true n []=130*unit n := by
    rw [point,ForwardRhythm.empty_scale,ForwardBounce.stage,Queue.vacant,
      ForwardRhythm.base,if_pos rfl,unit]
    omega
  rw [a,rate]

theorem far (h : End p O true n x i) (g : Track p O n [] z)
    (v : Read (data p).length x i e) :
    let d := (data p).length
    delta e≤1 ∧ budget d O+(now d x+walk x e)=
      140*budget d (unit n)+z.port.pose.lag := by
  obtain ⟨_,r,_,_,_,m,_⟩ := h.stop
  obtain rfl := v.unique r
  have u := (ForwardBeat.meeting g h v).2.1
  refine ⟨by unfold delta;split <;> decide,?_⟩
  dsimp only
  rw [arrival v,total,m.date,u,last,rate]
  rfl

end Rule30.ForwardJoin
