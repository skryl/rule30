import Rule30.HiddenTileDifferenceContact

/-!
The tied path stays silent while the detector passes through the
last ten plain segments. The check only uses the part of each hot
segment shared by all branch records.
-/
namespace Rule30.HiddenTile.Difference
open Ruler (frame)
open Pace Pace.Piece
open Balance (blanks launch)

set_option maxHeartbeats 5000000 in
theorem misses : ∀ n : Fin 2, ∀ u : Fin 68, ∀ r : Fin 8, 10*r.val+u.val<78+2*n.val →
    ¬∀ i : Fin 9,
      (if 69+2*n.val+i.val<10*r.val+u.val then
        (body middle u.val).testBit (147+2*n.val+i.val-(10*r.val+u.val))
      else
        (table middle u.val).low.testBit (69+2*n.val+i.val-(10*r.val+u.val)))=
      mark.testBit i.val := by decide +kernel

theorem middleClear {x : Row} {j : Int} {m t : Nat}
    (n : Nat) (hn : n<2) (h : Hot x j (blanks m)) (ht : t<68*m) :
    ¬Strip (frame x t) (j-10*↑m+1+2*↑n-↑t) 9 mark := by
  induction m generalizing x j t with
  | zero => omega
  | succ m ih =>
    rw [blanks,List.replicate_succ] at h
    by_cases e : 68≤t
    · have w := ih h.next (t:=t-68) (by omega)
      rw [←Ruler.add,show cost middle+(t-68)=t by change 68+(t-68)=t;omega,
        show j-↑(span middle)-10*↑m+1+2*↑n-↑(t-68)=j-10*↑(m+1)+1+2*↑n-↑t by
          change j-78-10*↑m+1+2*↑n-↑(t-68)=j-10*↑(m+1)+1+2*↑n-↑t;omega] at w
      exact w
    obtain ⟨c,g⟩ := h.strip t (by change t≤68;omega)
    change Cold (frame x t) (j-78) (0+t) (blanks m) at c
    rw [Nat.zero_add] at c
    by_cases far : 78+2*n≤10*m+t
    · exact clear c _ (by rw [(Balance.plain _).1];omega) (by omega)
    have high := Balance.common (Nat.lt_of_not_ge e) g
    intro fired
    apply misses ⟨n,hn⟩ ⟨t,by omega⟩ ⟨m,by omega⟩ (by dsimp;omega)
    intro i
    dsimp only
    have l := i.isLt
    have a := fired i.val l
    rw [←a]
    split
    · have low : Strip (frame x t) (j-78-78) 78 (body middle t) := by
        cases m with
        | zero => omega
        | succ m =>
          rw [blanks,List.replicate_succ,Cold] at c
          exact c.1
      have s := low (147+2*n+i.val-(10*m+t)) (by omega)
      rw [show j-78-78+↑(147+2*n+i.val-(10*m+t))=j-10*↑(m+1)+1+2*↑n-↑t+↑i.val by omega] at s
      exact s.symm
    have s := high (69+2*n+i.val-(10*m+t)) (by omega)
    rw [show j-↑(span middle)+↑(69+2*n+i.val-(10*m+t))=j-10*↑(m+1)+1+2*↑n-↑t+↑i.val by
      change j-78+↑(69+2*n+i.val-(10*m+t))=j-10*↑(m+1)+1+2*↑n-↑t+↑i.val;omega] at s
    exact s.symm

variable {x : Row} {w : List Bool} {k t : Nat}

theorem before (e : Calibrated x k w) (h : k≤w.count true) (ht : t<stop k w.length) :
    ¬detector.fires (run x t) := by
  rw [fires]
  by_cases slow : k<w.count true
  · have f : Installed x (launch k w.length) (pathTo k w++[]) := by
      rw [List.append_nil];exact e
    have a := size k w
    obtain ⟨j,p,r,c,b,d,_⟩ := f.slice t (by unfold stop at *;omega)
    rw [List.append_nil] at c
    rw [place] at b d
    exact clear c _ (by unfold gate stop at *;omega) (by unfold gate stop at *;omega)
  have s := leadSize k w
  rw [Calibrated,pathTo] at e
  by_cases early : t<68+ticks (lead k w)
  · obtain ⟨j,p,r,c,b,a,_⟩ := cut e t early
    apply clear c
    · rw [width_append,(Balance.plain _).1]
      unfold stop launch Balance.port Balance.time at *;omega
    unfold launch Balance.port Balance.time at *;omega
  let u := t-(68+ticks (lead k w))
  have z := middleClear 1 (by decide) e.travel (t:=u) (by unfold u stop at *;omega)
  rw [←Ruler.add,show 68+ticks (lead k w)+u=t by unfold u;omega,
    show launch k w.length-↑(width (lead k w))-10*↑(10:Nat)+1+2*↑(1:Nat)-↑u= -11-↑t by
      unfold u launch Balance.port Balance.time stop at *;omega] at z
  exact z

end Rule30.HiddenTile.Difference
