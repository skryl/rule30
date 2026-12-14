import Rule30.TransitJunctionTrain
import Rule30.TransitPanelInstall

/-!
The calibrated write always falls strictly between this scan's
crossing and the launch of the next one. A late lit cell in every
phase of the synchronized strip proves there is enough time.
-/
namespace Rule30.Transit.Junction
open Ruler Panel
open HeadContact (Train)

structure Site (e : Train) (i : Nat) where
  v : Bridge
  origin : v.x=e.seed
  edge : v.a=e.site
  address : v.j=e.ray i
  pace : v.p=e.spacing i
  far : Far e.site (e.ray i+3)

private def spot (p : Nat) :=
  if (wall p).testBit 43250 then 43250 else if (wall p).testBit 43251 then 43251
  else if (wall p).testBit 43253 then 43253 else 43254

private theorem lit (p : Nat) :
    43250≤spot p ∧ spot p<width ∧ (wall p).testBit (spot p)=true := by
  have q : ∀ u : Fin 16, 43250≤spot u.val ∧ spot u.val<width ∧
      (wall u.val).testBit (spot u.val)=true := by decide +kernel
  simpa only [spot,wall_mod] using q ⟨p%16,by omega⟩

variable {e : Train} {i : Nat}

theorem existsSite (f : Far e.site (e.ray i+3)) : Nonempty (Site e i) := by
  have r : Matches (frame e.seed (e.spacing i)) e.seed (e.ray i) := (rays e i).2
  obtain ⟨s,t,h⟩ := place e.start f (fun k u => r k (by omega)) (e.positive i)
  obtain ⟨w,z,m⟩ := place e.start (by unfold Far at *;omega : Far e.site (e.ray i))
    r (e.positive i)
  exact ⟨⟨⟨e.seed,e.site,e.ray i,e.spacing i,s,w,t,z,h,m⟩,rfl,rfl,rfl,rfl,f⟩⟩

theorem beyond (e : Train) (i : Nat) (hi : 1410050≤i) : Nonempty (Site e i) := by
  have := (e.bounds i).1
  exact existsSite (by unfold Far Train.ray;omega)

namespace Site
variable (s : Site e i)

private theorem slack {j : Int} {p : Port} {t : Nat} (u : e.ray i≤j)
    (h : Placed s.v.x s.v.a j s.v.p p t) : t+21600≤e.spacing i := by
  have b := (e.bounds i).2
  have f := s.far
  unfold Far Train.ray at f
  have late : 705024≤e.spacing i := by omega
  obtain ⟨q,z⟩ := synchronized e.start late
  obtain ⟨lo,hi,one⟩ := lit q
  have c := z _ hi
  rw [one] at c
  have pos := h.2.2.2
  rw [s.edge] at pos
  have align := p.driven.1
  apply Classical.byContradiction
  intro bad
  let k := e.site+↑(spot q)-2*↑(e.spacing i)
  have lt : k<e.site := by unfold k;unfold width at hi;omega
  have gt : e.ray i<k := by unfold k;omega
  have v := (rays e i).2 k gt
  change frame e.seed (e.spacing i) k=e.seed k at v
  rw [e.start.2 _ lt,frame,show k+↑(e.spacing i)=e.site-↑(e.spacing i)+↑(spot q)
    by unfold k;omega,c] at v
  contradiction

theorem first : s.v.first+21600≤e.spacing i :=
  s.slack (by have := s.address;omega) s.v.high

theorem second : s.v.second+21600≤e.spacing i :=
  s.slack (by rw [s.address];omega) s.v.low

theorem write_window (g : Program) (n : Nat) :
    e.spacing i*n+e.duration i<s.v.send g n ∧ s.v.send g n<e.spacing i*(n+1) := by
  have l := s.v.high.2.2.2
  rw [s.address,s.edge,Train.ray] at l
  have u := s.first
  obtain ⟨_,x,y,_⟩ := s.v.up.schedule g n
  unfold Packed.cut at x
  unfold Packed.finish at y
  unfold Train.duration Bridge.send Port.write
  rw [s.v.high.2.2.1,s.pace,Nat.mul_succ]
  omega

theorem read_window (k : Program) (n : Nat) :
    e.spacing i*(n+1)+e.duration i≤s.v.second+s.v.down.load k (n+1) ∧
      s.v.second+s.v.down.load k (n+1)<s.v.second+s.v.down.write k (n+1) ∧
      s.v.second+s.v.down.write k (n+1)<e.spacing i*(n+2) := by
  have l := s.v.low.2.2.2
  rw [s.address,s.edge,Train.ray] at l
  have u := s.second
  have y := (s.v.down.schedule k (n+1)).2.2.1
  unfold Packed.finish at y
  refine ⟨?_,Nat.add_lt_add_left (s.v.down.order k (n+1)).2.1 _,?_⟩
  · rw [Port.load,s.v.low.2.2.1,s.pace]
    unfold Train.duration
    omega
  rw [Port.write,s.v.low.2.2.1,s.pace,
    show e.spacing i*(n+2)=e.spacing i*(n+1)+e.spacing i by rw [Nat.mul_succ]]
  omega

theorem armed (n : Nat) : e.Armed i (frame e.seed (launch e i n)) := by
  rw [launch,day,Train.spacing,Nat.mul_assoc]
  exact e.armed i _

end Site
end Rule30.Transit.Junction
