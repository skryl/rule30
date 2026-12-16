import Rule30.PentaTwistQuiet

/-! The eastern port composes with Balance at arbitrary thresholds.
The arrival proof uses the final plain pieces of HiddenTileFirst. -/
namespace Rule30.HiddenTile.Balance.Socket
open Pace Pace.Piece
open Ruler (frame)
set_option Elab.async false
variable {x : Row} {a : Bool} {k t : Nat} {w : List Bool}

theorem Sends.positive (z : Sends x true) (h : w.count true<k) :
    detector.fires (run (panel x k w) (arrival w)) := by
  have e := z.pulse k w rfl
  rw [covered h] at e
  have g := e.travel.word
  have l := shape w (17*(w.count true+1))
  rw [←Ruler.add,l.1,l.2.1,show 68+(7140*w.length+170*w.count true+68*(17*(w.count true+1)))=
    arrival w by unfold arrival;omega,
    show launch k w.length-↑(8280*w.length+78*(17*(w.count true+1)))=
      -12-↑(arrival w) by unfold arrival launch port time;omega] at g
  rw [fires]
  intro i hi
  rw [east _ _ _ _ _ (by unfold port time arrival;omega)]
  exact g i hi

theorem Sends.first (s : Sends x true) (h : w.count true<k) (ht : t<arrival w) :
    ¬detector.fires (run (panel x k w) t) := by
  rw [fires]
  intro g
  have z : Strip (frame (full x k w) t) (-12-↑t) 13 mark := by
    intro i hi
    rw [←east x k w t _ (by unfold port time arrival at *;omega)]
    exact g i hi
  let m := 17*(w.count true+1)
  have seq : pieces k w=payload w++(blanks m++(blanks (17*k-m)++tail)) := by
    rw [covered h,part,List.append_assoc]
  have cost : ticks (payload w)=7140*w.length+170*w.count true := by
    rw [payload,duration,(ten_size _).1,(ten_size _).2];omega
  have dist : launch k w.length-↑(width (payload w))+↑(68+ticks (payload w))= -12+10*↑m := by
    rw [cost,(spanOf _).1];unfold launch port time m;omega
  by_cases early : t<68+ticks (payload w)
  · obtain ⟨j,p,r,c,b,a,_⟩ := s.protect seq early
    apply c.clear (-12-↑t) _ _ z
    · rw [width_append,width_append,(plain _).1];omega
    unfold m at *;omega
  have extra : ∃ bs, blanks (17*k-m)++tail=middle::bs := by
    generalize 17*k-m=n
    cases n with
    | zero => exact ⟨[middle,middle],rfl⟩
    | succ n => exact ⟨blanks n++tail,by simp only [blanks,List.replicate_succ,List.cons_append]⟩
  obtain ⟨bs,r⟩ := extra
  have full := s.pulse k w rfl
  rw [seq,r] at full
  have e := noMid full.travel (t:=t-(68+ticks (payload w))) (by
    unfold m arrival at *;omega)
  rw [←Ruler.add,←Ruler.add,←Nat.add_assoc,show 68+ticks (payload w)+(t-(68+ticks (payload w)))=t by omega,
    show launch k w.length-↑(width (payload w))-10*↑m-↑(t-(68+ticks (payload w)))=
      -12-↑t by omega] at e
  exact e z

theorem Sends.alarm (h : Sends x a) (k : Nat) (w : List Bool) :
    detector.eventually (panel x k w) ↔ a=true ∧ w.count true<k := by
  constructor
  · rintro ⟨t,f⟩
    have g : ¬(a=false ∨ k≤w.count true) := fun z => h.silent z t f
    simp at g;exact g
  rintro ⟨rfl,g⟩
  exact ⟨_,h.positive g⟩

theorem Sends.reading (h : Sends x a) (k : Nat) (w : List Bool) (t : Nat) :
    firstAt (panel x k w) t ↔ (a=true ∧ w.count true<k) ∧ t=arrival w := by
  constructor
  · rintro ⟨f,g⟩
    obtain ⟨rfl,z⟩ := (h.alarm k w).mp ⟨t,f⟩
    exact ⟨⟨rfl,z⟩,Nat.le_antisymm (g _ (h.positive z)) (Nat.le_of_not_lt fun c => h.first z c f)⟩
  rintro ⟨⟨rfl,z⟩,rfl⟩
  exact ⟨h.positive z,fun _ f => Nat.le_of_not_lt fun c => h.first z c f⟩

end Rule30.HiddenTile.Balance.Socket
