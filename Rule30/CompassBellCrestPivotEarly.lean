import Rule30.CompassBellCrestPivotCheck

namespace Rule30.HiddenTile.Difference.Pivot
open Ruler (frame)
open Pace Pace.Piece
open Balance (blanks launch)

def mark : Nat := 0
def detector : Detector where
  start := -14
  pattern := List.ofFn fun i : Fin 6 => mark.testBit i.val
  nonempty := by simp

theorem fires (x : Row) (t : Nat) :
    detector.fires (run x t) ↔ Strip (frame x t) (-14-↑t) 6 mark := by
  simp only [Detector.fires,detector,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h i hi
    rw [frame,show (-14:Int)-↑t+↑i+↑t= -14+↑i by omega]
    exact h ⟨i,by simp;omega⟩
  intro h i
  have l : i.val<6 := i.isLt
  have g := h i.val l
  rw [frame,show (-14:Int)-↑t+↑i.val+↑t= -14+↑i.val by omega] at g
  exact g

set_option maxHeartbeats 6000000 in
theorem internal (b : Piece) : ∀ t : Fin 17, ∀ i : Fin (span b),
    i.val+6≤span b → (body b t.val >>> i.val)%2^6≠mark := by
  cases b <;> decide +kernel

set_option maxHeartbeats 8000000 in
theorem boundary (a b : Piece) : ∀ t : Fin 17, ∀ k : Fin 6, 1≤k.val →
    ((2^(span a)*body b t.val+body a (t.val+phase b)) >>> (span a-k.val))%2^6≠mark := by
  cases a <;> cases b <;> decide +kernel

theorem window {x : Row} {j i : Int} {k p : Nat}
    (w : Strip x j k p) (lo : j≤i) (hi : i+6≤j+↑k) (h : Strip x i 6 mark) :
    (p >>> (i-j).toNat)%2^6=mark := by
  have sz : mark%2^6=mark := by decide
  conv => rhs;rw [←sz]
  apply Nat.eq_of_testBit_eq
  intro u
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases l : u<6
  · rw [Nat.testBit_shiftRight,←w _ (by omega),←h _ l,
      show j+↑((i-j).toNat+u)=i+↑u by omega]
  simp [l]

theorem clear {x : Row} {j : Int} {p : Nat} {bs : List Piece} (h : Cold x j p bs)
    (i : Int) (lo : j-↑(width bs)≤i) (hi : i+6≤j) : ¬Strip x i 6 mark := by
  induction bs generalizing j p with
  | nil => rw [width] at lo;omega
  | cons b bs ih =>
    rw [width] at lo
    rw [Cold] at h
    by_cases right : j-↑(span b)≤i
    · intro hit
      have z := window h.1 right (by omega) hit
      have e := internal b ⟨p%17,by omega⟩ ⟨(i-(j-↑(span b))).toNat,by omega⟩
        (by dsimp;omega)
      dsimp only [body] at e z
      rw [Nat.mod_mod] at e
      exact e z
    by_cases left : i+6≤j-↑(span b)
    · exact ih h.2 (by omega) left
    intro hit
    cases bs with
    | nil => rw [width] at lo;omega
    | cons a rest =>
      rw [Cold] at h
      have m : 6≤span a := by cases a <;> decide
      have n : 6≤span b := by cases b <;> decide
      let k := (j-↑(span b)-i).toNat
      have z := window (join h.2.1 h.1 (parts _ _).1) (by omega) (by omega) hit
      have e := boundary a b ⟨p%17,by omega⟩ ⟨k,by unfold k;omega⟩ (by dsimp;unfold k;omega)
      dsimp only [body] at e z
      rw [Nat.mod_mod,show (p%17+phase b)%17=(p+phase b)%17 by omega,
        show span a-k=(i-(j-↑(span b)-↑(span a))).toNat by unfold k;omega] at e
      exact e z

set_option maxHeartbeats 5000000 in
theorem misses : ∀ u : Fin 68, ∀ r : Fin 8, 10*r.val+u.val<74 →
    ¬∀ i : Fin 6,
      (if 68+i.val<10*r.val+u.val then
        (body middle u.val).testBit (146+i.val-(10*r.val+u.val))
      else
        (table middle u.val).low.testBit (68+i.val-(10*r.val+u.val)))=
      mark.testBit i.val := by decide +kernel

theorem middleClear {x : Row} {j : Int} {m t : Nat}
    (h : Hot x j (blanks m)) (ht : t<68*m) :
    ¬Strip (frame x t) (j-10*↑m-↑t) 6 mark := by
  induction m generalizing x j t with
  | zero => omega
  | succ m ih =>
    rw [blanks,List.replicate_succ] at h
    by_cases e : 68≤t
    · have w := ih h.next (t:=t-68) (by omega)
      rw [←Ruler.add,show cost middle+(t-68)=t by change 68+(t-68)=t;omega,
        show j-↑(span middle)-10*↑m-↑(t-68)=j-10*↑(m+1)-↑t by
          change j-78-10*↑m-↑(t-68)=j-10*↑(m+1)-↑t;omega] at w
      exact w
    obtain ⟨c,g⟩ := h.strip t (by change t≤68;omega)
    change Cold (frame x t) (j-78) (0+t) (blanks m) at c
    rw [Nat.zero_add] at c
    by_cases far : 74≤10*m+t
    · exact clear c _ (by rw [(Balance.plain _).1];omega) (by omega)
    have high := Balance.common (Nat.lt_of_not_ge e) g
    intro fired
    apply misses ⟨t,by omega⟩ ⟨m,by omega⟩ (by dsimp;omega)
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
      have s := low (146+i.val-(10*m+t)) (by omega)
      rw [show j-78-78+↑(146+i.val-(10*m+t))=j-10*↑(m+1)-↑t+↑i.val by omega] at s
      exact s.symm
    have s := high (68+i.val-(10*m+t)) (by omega)
    rw [show j-↑(span middle)+↑(68+i.val-(10*m+t))=j-10*↑(m+1)-↑t+↑i.val by
      change j-78+↑(68+i.val-(10*m+t))=j-10*↑(m+1)-↑t+↑i.val;omega] at s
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
  have z := middleClear e.travel (t:=u) (by unfold u stop at *;omega)
  rw [←Ruler.add,show 68+ticks (lead k w)+u=t by unfold u;omega,
    show launch k w.length-↑(width (lead k w))-10*↑(10:Nat)-↑u= -14-↑t by
      unfold u launch Balance.port Balance.time stop at *;omega] at z
  exact z

end Rule30.HiddenTile.Difference.Pivot
