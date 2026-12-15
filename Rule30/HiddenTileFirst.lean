import Rule30.HiddenTilePacket

/-!
The specified acceptance tick is the **first** hit. The only close
approach before that tick occurs in the final nine plain segments.
There the first twelve detector sites already exclude a hit.
-/
namespace Rule30.HiddenTile.Balance
open Ruler (frame)
open Pace Pace.Piece

set_option maxHeartbeats 9000000 in
theorem extent : ∀ u : Fin 68,
    let s := table middle u.val
    s.low<2^s.bits ∧ 80≤s.bits+u.val ∧
    ∀ i : Fin s.count, 80≤s.width i.val+u.val := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem misses : ∀ u : Fin 68, ∀ r : Fin 9, 10*r.val+u.val≤80 →
    ¬∀ i : Fin 12,
      (if 68+i.val<10*r.val+u.val then
        (body middle u.val).testBit (146+i.val-(10*r.val+u.val))
      else
        (table middle u.val).low.testBit (68+i.val-(10*r.val+u.val)))=
      mark.testBit i.val := by decide +kernel

theorem common {x : Row} {j : Int} {u : Nat} (hu : u<68)
    (g : (table middle u).On x j) :
    Strip x j (80-u) (table middle u).low := by
  obtain ⟨i,hi,w⟩ := g
  obtain ⟨l,b,e⟩ := extent ⟨u,hu⟩
  have z := e ⟨i,hi⟩
  dsimp only at l b z
  intro k hk
  rw [w k (by omega),Book.value,Nat.shiftLeft_eq,Nat.add_comm,Nat.mul_comm,
    Nat.testBit_two_pow_mul_add _ l,if_pos (by omega)]

theorem noMid {x : Row} {j : Int} {bs : List Piece} {m t : Nat}
    (h : Hot x j (blanks m++middle::bs)) (ht : t<68*m) :
    ¬Strip (frame x t) (j-10*↑m-↑t) 13 mark := by
  induction m generalizing x j t with
  | zero => omega
  | succ m ih =>
    rw [blanks,List.replicate_succ,List.cons_append] at h
    by_cases e : 68≤t
    · have w := ih h.next (t:=t-68) (by omega)
      rw [←Ruler.add,show cost middle+(t-68)=t by change 68+(t-68)=t;omega,
        show j-↑(span middle)-10*↑m-↑(t-68)=j-10*↑(m+1)-↑t by
          change j-78-10*↑m-↑(t-68)=j-10*↑(m+1)-↑t;omega] at w
      exact w
    obtain ⟨c,g⟩ := h.strip t (by change t≤68;omega)
    change Cold (frame x t) (j-78) (0+t) (blanks m++middle::bs) at c
    rw [Nat.zero_add] at c
    by_cases far : 81≤10*m+t
    · exact c.clear _ (by rw [width_append,(plain _).1];omega) (by omega)
    have low : Strip (frame x t) (j-78-78) 78 (body middle t) := by
      cases m with
      | zero => exact c.1
      | succ m =>
        rw [blanks,List.replicate_succ,List.cons_append,Cold] at c
        exact c.1
    have high := common (Nat.lt_of_not_ge e) g
    intro fired
    apply misses ⟨t,by omega⟩ ⟨m,by omega⟩ (by dsimp;omega)
    intro i
    dsimp only
    have l := i.isLt
    have a := fired i.val (by omega)
    rw [←a]
    split
    · have s := low (146+i.val-(10*m+t)) (by omega)
      rw [show j-78-78+↑(146+i.val-(10*m+t))=j-10*↑(m+1)-↑t+↑i.val by omega] at s
      exact s.symm
    have s := high (68+i.val-(10*m+t)) (by omega)
    rw [show j-↑(span middle)+↑(68+i.val-(10*m+t))=j-10*↑(m+1)-↑t+↑i.val by
      change j-78+↑(68+i.val-(10*m+t))=j-10*↑(m+1)-↑t+↑i.val;omega] at s
    exact s.symm

theorem first {w : List Bool} {k t : Nat} (h : w.count true<k) (ht : t<arrival w) :
    ¬detector.fires (run ((code k).row w) t) := by
  rw [encoded,fires]
  intro g
  have z : Strip (frame (raw k w) t) (-12-↑t) 13 mark := by
    intro i hi
    rw [←upper k w t _ (by unfold port time arrival at *;omega)]
    exact g i hi
  let m := 17*(w.count true+1)
  have full := installed k w
  have seq : pieces k w=payload w++(blanks m++(blanks (17*k-m)++tail)) := by
    rw [covered h,part,List.append_assoc]
  rw [seq] at full
  have cost : ticks (payload w)=7140*w.length+170*w.count true := by
    rw [payload,duration,(ten_size _).1,(ten_size _).2];omega
  have dist : launch k w.length-↑(width (payload w))+↑(68+ticks (payload w))= -12+10*↑m := by
    rw [cost,(spanOf _).1];unfold launch port time m;omega
  by_cases early : t<68+ticks (payload w)
  · obtain ⟨j,p,r,c,b,a,_⟩ := full.slice t early
    apply c.clear (-12-↑t) _ _ z
    · rw [width_append,width_append,(plain _).1];omega
    unfold m at *;omega
  have extra : ∃ bs, blanks (17*k-m)++tail=middle::bs := by
    generalize 17*k-m=n
    cases n with
    | zero => exact ⟨[middle,middle],rfl⟩
    | succ n => exact ⟨blanks n++tail,by simp only [blanks,List.replicate_succ,List.cons_append]⟩
  obtain ⟨bs,r⟩ := extra
  rw [r] at full
  have e := noMid full.travel (t:=t-(68+ticks (payload w))) (by
    unfold m arrival at *;omega)
  rw [←Ruler.add,show 68+ticks (payload w)+(t-(68+ticks (payload w)))=t by omega,
    show launch k w.length-↑(width (payload w))-10*↑m-↑(t-(68+ticks (payload w)))=
      -12-↑t by omega] at e
  exact e z

theorem earliest {w : List Bool} {k : Nat} (h : w.count true<k) :
    detector.fires (run ((code k).row w) (arrival w)) ∧
    ∀ t, detector.fires (run ((code k).row w) t) → arrival w≤t := by
  constructor
  · rw [encoded];exact capture h
  intro t g
  exact Nat.le_of_not_lt fun l => first h l g

def firstAt (x : Row) (t : Nat) :=
  detector.fires (run x t) ∧ ∀ u, detector.fires (run x u) → t≤u

theorem reading (w : List Bool) (k t : Nat) :
    firstAt ((code k).row w) t ↔ w.count true<k ∧ t=arrival w := by
  constructor
  · rintro ⟨z,a⟩
    have l := (correct k w).mp ⟨t,z⟩
    have e := earliest l
    exact ⟨l,Nat.le_antisymm (a _ e.1) (e.2 t z)⟩
  rintro ⟨h,rfl⟩
  exact earliest h

theorem pairReading (w : List Bool) (t : Nat) :
    firstAt (nonzero.row w) t ↔ 2*w.count true≠w.length ∧
      t=1224+7140*(w.length*w.length)+2652*(w.count true*(w.length-w.count true)) := by
  let k := ((pairs w w).length+1)/2
  have eq : (pairs w w).count true<k ↔ 2*w.count true≠w.length :=
    (correct k (pairs w w)).symm.trans (unequal w)
  change firstAt ((code k).row (pairs w w)) t ↔ _
  rw [reading,eq,arrival,pairSize,pairCount,Nat.mul_comm (w.length-w.count true)]
  omega

end Rule30.HiddenTile.Balance
