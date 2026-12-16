import Rule30.DoubleTapePentRadixTripleStreamExample

/-! For every periodic data pair, the two one-letter CTS inputs
share an exterior and differ at one raw high opcode bit. The false
input disables the entire future stream, including high data. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst.Head
open Birch (Exterior)
open Fir (view)
open Tag (Alarm)

def original (p : Schedule) := pack (Station.deck p.operations 0) 0

theorem prepared (p : Schedule) : Installed (original p) p := Station.initial _ _

variable {x : Row} {p : Schedule} {a d : Nat}

theorem west (h : Exterior (Station.deck p.operations 0) a d) :
    Exterior (run (original p) 60242) (a+60242) d := by
  intro k
  let j : Int := -1-↑(a+60242+k)
  have z : run (view (original p) (-↑d)) 60242 j=run (original p) 60242 j := by
    apply light_cone
    intro i _ q
    have u : i< -↑a := by unfold j at q;omega
    rw [view,original,pack,pack,if_pos (by omega),if_pos (by omega)]
    have w := h (-i-1-↑a).toNat
    rw [show (-1:Int)-↑(a+(-i-1-↑a).toNat+d)= -↑d+i by omega,
        show (-1:Int)-↑(a+(-i-1-↑a).toNat)=i by omega] at w
    exact w
  rw [Fir.view_run,view,show -(↑d:Int)+j= -1-↑(a+60242+k+d) by unfold j;omega] at z
  exact z

theorem east (p : Schedule) (j : Int) (l : ↑(60242:Nat)+11≤j) :
    run (original p) 60242 j=false := by
  rw [←Tag.east 60242 j l]
  apply light_cone
  intro i q _
  rw [original,Tag.original,pack,pack,if_neg (by omega),if_neg (by omega)]

theorem shared (h : p.Repeats d) :
    ∃e : Encoding,∀b,e.row [b]=changed (original p) b := by
  obtain ⟨a,s,l,_,q⟩ := (p.periodic h).exterior
  exact ⟨_,Tag.common l (west q) (east p) (by decide : (0:Int)≤4289) (by decide)⟩

theorem off (s : Installed x p) : Alarm (changed x false) 10260 := by
  intro t
  have g := s.head false
  simp [store] at g
  change Station.Ready _ _ _ 4 at g
  have u := g.shifted (by decide) t
  have h : (∃r,t=9295+anchor r ∧ state (Station.maps p.operations) 1 4 r=4) ↔
      ∃r,t=10260+period*r := by
    apply exists_congr
    intro r
    simp only [p.stopped,anchor,and_true]
    omega
  exact ⟨u.1.trans h,u.2.trans h⟩

theorem on (s : Installed x p) (t : Nat) :
    (found (changed x true) t ↔ ∃r,t=10260+period*r ∧ p.dead (r+1)) ∧
    (detector.fires (run (changed x true) t) ↔ ∃r,t=10260+period*r ∧ p.dead (r+1)) := by
  have h : (∃r,60242+t=anchor r ∧ p.dead r) ↔ ∃r,t=10260+period*r ∧ p.dead (r+1) := by
    constructor
    · rintro ⟨_|r,e,q⟩
      · unfold anchor period at e;omega
      exact ⟨r,by unfold anchor period at *;omega,q⟩
    rintro ⟨r,e,q⟩
    exact ⟨r+1,by unfold anchor period at *;omega,q⟩
  have v : found (run x 60242) t ↔ found x (60242+t) := by
    simp only [found,Nat.add_assoc,run_add x 60242]
  rw [s.same,v,←run_add]
  exact ⟨(s.dates _).1.trans h,(s.dates _).2.trans h⟩

theorem experiment (a : p.Repeats d) :
    ∃e : Encoding,
      (∀z,e.row [true] z≠e.row [false] z ↔ z=4289) ∧
      Alarm (e.row [false]) 10260 ∧
      (∀t,detector.fires (run (e.row [true]) t) ↔ ∃r,t=10260+period*r ∧ p.dead (r+1)) ∧
      ∀b,(switched a).Rel (CTS.initial _ [b]) (e.row [b]) ∧
        (Halts CTS.next CTS.halted (CTS.initial (p.source d a.1) [b]) ↔
          detector.eventually (e.row [b])) := by
  obtain ⟨e,r⟩ := shared a
  have s := prepared p
  refine ⟨e,fun z => ?_,?_,fun t => ?_,fun b => ?_⟩
  · rw [r,r];exact Tag.Head.one _ _
  · rw [r];exact off s
  · rw [r];exact (on s t).2
  rw [r]
  exact ⟨.inl ⟨_,b,s,rfl,rfl⟩,s.correct a b⟩

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst.Head
