import Rule30.CollisionCutoffLace

/-! The initializer has two disjoint slots per pair. All other
sites, including the timing stripe, depend only on the length. -/
namespace Rule30.Collision.Cutoff.Lace
open Packet Plan.Packed Ruler Weighted
open Chain (Pair)

def originAt (n i : Nat) : Int := 132+8266*↑n-3586*↑i
def front (a : Bool) : Op := if a then 0 else 1
def back (b : Bool) : List Op := [if b then minus else 2,if b then 1 else minus]
def fixed : List Op := [plus,2,minus,plus,2,minus,2]

theorem decomposition (a b : Bool) : group (a,b)=[0,front a]++back b++fixed := rfl
theorem address (w : List Pair) : Index.origin (base w) (program w)=originAt w.length 0 := by
  have h := (boundaries w).2
  unfold originAt
  unfold east at h
  omega

private theorem carry (g : List Pair) (p u v : List Op) (i j : Int) (e : i<j)
    (h : i<j-↑(cells p) → Route.bits g u (j-↑(cells p)) i=Route.bits g v (j-↑(cells p)) i) :
    Route.bits g (p++u) j i=Route.bits g (p++v) j i := by
  induction p generalizing j with
  | nil =>
    rw [cells,Int.natCast_zero,Int.sub_zero] at h
    exact h e
  | cons c p ih =>
    rw [List.cons_append,List.cons_append,Route.bits,Route.bits]
    dsimp only
    split
    · apply ih _ (by assumption)
      rw [cells,Int.natCast_add,←Int.sub_sub] at h
      exact h
    rfl

private theorem copy (g : List Pair) (p u : List Op) (i j : Int) (h : i<j-↑(cells p)) :
    Route.bits g (p++u) j i=Route.bits g u (j-↑(cells p)) i := by
  induction p generalizing j with
  | nil => simp [cells]
  | cons c p ih =>
    rw [List.cons_append,Route.bits]
    dsimp only
    rw [cells,Int.natCast_add,←Int.sub_sub] at h ⊢
    rw [if_pos (by omega),ih _ h]

theorem replace (u v : List Pair) (a b c d : Bool) (i : Int)
    (h : let j := originAt (u.length+1+v.length) u.length
         (a=c ∨ i<j-652 ∨ j-326≤i) ∧ (b=d ∨ i<j-1304 ∨ j-652≤i)) :
    input (u++(a,b)::v) i=input (u++(c,d)::v) i := by
  let n := u.length+1+v.length
  let g := guards (Index.guards (2340*n))
  let j := originAt n u.length
  have l (p : Pair) : (u++p::v).length=n := by simp [n];omega
  have z (p : Pair) : input (u++p::v) i=if i<port (2340*n) then setup (2340*n) i
      else Route.load (originAt n 0) g (program u++(group p++program v)) 1 i := by
    rw [input,board,raw,Index.load,address,base,l]
    have e : Index.tape (2340*n) []=g := by simp [Index.tape,Index.memory,g,guards]
    rw [e]
    simp [program]
  rw [z,z]
  split
  · rfl
  rw [Route.load,Route.load]
  split
  · rename_i e
    apply carry _ _ _ _ _ _ e
    rw [show originAt n 0-↑(cells (program u))=j by
      rw [(timed u).2.2];unfold j originAt;omega]
    intro r
    change (a=c ∨ i<j-652 ∨ j-326≤i) ∧ (b=d ∨ i<j-1304 ∨ j-652≤i) at h
    have f (p : Bool) : width (front p)=326 := by cases p <;> rfl
    have y (p : Bool) : cells (back p)=652 := by cases p <;> rfl
    rw [decomposition,decomposition,List.append_assoc,List.append_assoc,List.append_assoc,
      List.append_assoc]
    apply carry _ [0] _ _ _ _ r
    rw [show cells [0]=326 by rfl]
    intro s
    change Route.bits g (front a::(back b++(fixed++program v))) (j-↑(326:Nat)) i=
      Route.bits g (front c::(back d++(fixed++program v))) (j-↑(326:Nat)) i
    rw [Route.bits,Route.bits]
    dsimp only
    rw [f,f]
    split
    · rename_i m
      by_cases o : b=d
      · rw [o]
      have y1 := h.2.resolve_left o
      have l2 : i<j-↑(326:Nat)-↑(326:Nat)-↑(cells (back b)) := by rw [y];omega
      have l3 : i<j-↑(326:Nat)-↑(326:Nat)-↑(cells (back d)) := by rw [y];omega
      rw [copy _ (back b) _ _ _ l2,copy _ (back d) _ _ _ l3,y,y]
    have o : a=c := h.1.resolve_right (by omega)
    rw [o]
  rfl

private theorem cut {x : Row} {j : Int} {w : List Pair} (u v : List Op)
    (h : Route.Tape x j w (u++v)) : Route.Tape x (j-cells u) w v := by
  induction u generalizing j with
  | nil => simpa only [cells,Int.natCast_zero,Int.sub_zero] using h
  | cons c u ih =>
    rw [cells,Int.natCast_add,← Int.sub_sub]
    exact ih h.2

theorem copies (u v : List Pair) (a b : Bool) :
    let w := u++(a,b)::v
    let j := originAt w.length u.length
    input w (j-578)=a ∧ input w (j-870)=b := by
  let w := u++(a,b)::v
  let j := originAt w.length u.length
  have l : u.length<w.length := by simp [w]
  have q := (loaded (base w) (program w)).1
  rw [address] at q
  have z := cut (program u) (group (a,b)++program v) (by
    rw [show program u++(group (a,b)++program v)=program w by simp [program,w]]
    exact q : Route.Tape (raw (base w) (program w)) (originAt w.length 0)
      (guards (Index.guards (base w))) _)
  rw [show originAt w.length 0-↑(cells (program u))=j by
    rw [(timed u).2.2];unfold j originAt;omega] at z
  have r : port (base w)≤j-870 := by
    rw [port,date]
    unfold ring j originAt
    omega
  change input w (j-578)=a ∧ input w (j-870)=b
  rw [input,board,board,if_neg (by omega),if_neg (by omega)]
  cases a <;> cases b <;> constructor
  all_goals first
    | have e := z.2.1 74 (by decide)
      rw [show j-578=j-↑(width 0)-↑(width 0)+↑(74:Nat) by rw [show width 0=326 by rfl];omega]
      exact e.symm
    | have e := z.2.2.1 108 (by decide)
      rw [show j-870=j-↑(width 0)-↑(width 0)-↑(width 0)+↑(108:Nat) by
        rw [show width 0=326 by rfl];omega]
      exact e.symm

end Rule30.Collision.Cutoff.Lace
