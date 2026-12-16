import Rule30.PentaLeverCompare
import Rule30.HiddenTileFirst

/-! Excluding earlier hits on the enabled branch, by the spacing
and marker bounds from HiddenTileFirst. -/
namespace Rule30.HiddenTile.Balance.Lever
open Ruler (frame)
open Pace Pace.Piece
set_option Elab.async false
variable {k t : Nat} {w : List Bool}

/-- Both settings preserve each as yet untouched block. -/
theorem protectedSlice {bs extra : List Piece} (a : Bool)
    (e : pieces k w=bs++extra) (ht : t<68+ticks bs) :
    ∃ j p rest, Cold (frame (source a k w) t) j p (rest++extra) ∧
      j-↑(width rest)=launch k w.length-↑(width bs) ∧
      launch k w.length-↑(width bs)+↑(68+ticks bs)-102≤j+↑t ∧
      (p+offset rest)%17=(t+offset bs)%17 := by
  have g := west bs
  cases a
  case true =>
    have c := resting k w t
    rw [e] at c
    exact ⟨_,_,bs,c,rfl,by omega,rfl⟩
  by_cases b : t<68
  · have c := (approach k w t (by omega)).1
    rw [e] at c
    exact ⟨_,_,bs,c,rfl,by omega,rfl⟩
  have p := pulse k w
  rw [e] at p
  obtain ⟨j,q,r,c,v,y,o⟩ := p.slice (t-68) (by omega)
  rw [←Ruler.add,show 68+(t-68)=t by omega] at c
  exact ⟨j,q,r,c,v,by omega,by omega⟩

theorem first {w : List Bool} {k t : Nat} (h : w.count true<k) (ht : t<arrival w) :
    ¬detector.fires (run (panel false k w) t) := by
  rw [fires]
  intro g
  have z : Strip (frame (source false k w) t) (-12-↑t) 13 mark := by
    intro i hi
    rw [←east false k w t _ (by unfold port time arrival at *;omega)]
    exact g i hi
  let m := 17*(w.count true+1)
  have seq : pieces k w=payload w++(blanks m++(blanks (17*k-m)++tail)) := by
    rw [covered h,part,List.append_assoc]
  have cost : ticks (payload w)=7140*w.length+170*w.count true := by
    rw [payload,duration,(ten_size _).1,(ten_size _).2];omega
  have dist : launch k w.length-↑(width (payload w))+↑(68+ticks (payload w))= -12+10*↑m := by
    rw [cost,(spanOf _).1];unfold launch port time m;omega
  by_cases early : t<68+ticks (payload w)
  · obtain ⟨j,p,r,c,b,a,_⟩ := protectedSlice false seq early
    apply c.clear (-12-↑t) _ _ z
    · rw [width_append,width_append,(plain _).1];omega
    unfold m at *;omega
  have extra : ∃ bs, blanks (17*k-m)++tail=middle::bs := by
    generalize 17*k-m=n
    cases n with
    | zero => exact ⟨[middle,middle],rfl⟩
    | succ n => exact ⟨blanks n++tail,by simp only [blanks,List.replicate_succ,List.cons_append]⟩
  obtain ⟨bs,r⟩ := extra
  have full := pulse k w
  rw [seq,r] at full
  have e := noMid full.travel (t:=t-(68+ticks (payload w))) (by
    unfold m arrival at *;omega)
  rw [←Ruler.add,←Ruler.add,←Nat.add_assoc,show 68+ticks (payload w)+(t-(68+ticks (payload w)))=t by omega,
    show launch k w.length-↑(width (payload w))-10*↑m-↑(t-(68+ticks (payload w)))=
      -12-↑t by omega] at e
  exact e z

theorem reading (a : Bool) (k : Nat) (w : List Bool) (t : Nat) :
    firstAt (panel a k w) t ↔ (a=false ∧ w.count true<k) ∧ t=arrival w := by
  constructor
  · rintro ⟨f,g⟩
    obtain ⟨rfl,h⟩ := (exact a k w).mp ⟨t,f⟩
    exact ⟨⟨rfl,h⟩,Nat.le_antisymm (g _ (positive h)) (Nat.le_of_not_lt fun z => first h z f)⟩
  rintro ⟨⟨rfl,h⟩,rfl⟩
  exact ⟨positive h,fun _ f => Nat.le_of_not_lt fun z => first h z f⟩

end Rule30.HiddenTile.Balance.Lever
