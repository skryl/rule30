import Rule30.CollisionCutoffFeedAlarm

/-! Exact intervention dates, literal values before the edits, and
coincidence with ordinary Rule 30 if the supplied bits are unchanged. -/
namespace Rule30.Collision.Cutoff.Lace
open Packet Ruler Weighted
open Chain (Pair quietTape)
set_option maxRecDepth 7000
set_option maxHeartbeats 5000000

def point (j : Int) (u : Feed) := j+↑(delay u)-3586*↑u.length-212
def update (j : Int) : Feed → Nat → Row → Row
  | [],_,x => x
  | c::w,t,x =>
    if t<cost c then (if t=432 then set x (j-220) c.p else x)
    else update (shift j c) w (t-cost c) x

theorem beginAt (j : Int) (x : Row) (w : Feed) : trace j x w 0=x := by
  cases w <;> rfl

theorem inside (j : Int) (x : Row) (c : Token) (w : Feed) (t : Nat)
    (l : 432<t) (r : t≤cost c) :
    trace j x (c::w) t=run (insert j x c) (t-432) := by
  rw [trace,if_neg (by omega)]
  split
  · rfl
  rw [show t=cost c by omega,Nat.sub_self,beginAt]
  rfl

theorem transition (j : Int) (x : Row) (w : Feed) (t : Nat) :
    trace j x w (t+1)=Rule30.step (update j w t (trace j x w t)) := by
  induction w generalizing j x t with
  | nil => rfl
  | cons c w ih =>
    rw [update]
    split
    · by_cases a : t<432
      · rw [if_neg (by omega),trace,if_pos (by omega),trace,if_pos (by omega),run]
      rw [inside _ _ _ _ _ (by omega) (by omega)]
      by_cases e : t=432
      · rw [e,if_pos rfl,trace,if_pos (by decide)]
        rfl
      rw [if_neg e,inside _ _ _ _ _ (by omega) (by omega),show t+1-432=t-432+1 by omega,run]
    rename_i r
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt r)
    rw [Nat.add_assoc,tail,tail,Nat.add_sub_cancel_left,ih]

theorem selected (j : Int) (u v : Feed) (c : Token) :
    update j (u++c::v) (delay u+432)=fun x => set x (point j u-8) c.p := by
  induction u generalizing j with
  | nil =>
    funext x
    rw [List.nil_append,show delay []=0 by rfl,Nat.zero_add,update,
      if_pos (by have := costBound c;omega),if_pos rfl,
      show point j []-8=j-220 by rw [point,show delay []=0 by rfl,List.length_nil];omega]
  | cons d u ih =>
    funext x
    rw [List.cons_append,delay_cons,Nat.add_assoc,update,if_neg (by omega),
      Nat.add_sub_cancel_left,ih,show point j (d::u)=point (shift j d) u by
        rw [point,point,delay_cons,List.length_cons];unfold shift;omega]

theorem sourcePin {x : Row} {j : Int} {r : List Pair} (u v : Feed) (c : Token)
    (h : Route.Tape x j r (program (initial (u++c::v)))) (o : quietTape r)
    (g : Has x j 16 (trit.state 1)) :
    trace j x (u++c::v) (delay u+432) (point j u)=c.a := by
  induction u generalizing j x with
  | nil =>
    have b := operand (staged (cs:=program (initial v)) c h o g).2
    rw [List.nil_append,show delay []=0 by rfl,Nat.zero_add,trace,if_pos (by decide),
      show point j []=j-220+8 by rw [point,show delay []=0 by rfl,List.length_nil];omega]
    exact b
  | cons d u ih =>
    obtain ⟨p,q⟩ := send (cs:=program (initial (u++c::v))) d h o g
    rw [List.cons_append,delay_cons,Nat.add_assoc,tail,
      show point j (d::u)=point (shift j d) u by
        rw [point,point,delay_cons,List.length_cons];unfold shift;omega]
    exact ih p q

theorem physical (u v : Feed) (c : Token) :
    let w := u++c::v
    live w (delay u+432) (point (startAt w) u)=c.a := by
  let w := u++c::v
  obtain ⟨h,z⟩ := loaded (total w) (program (initial w))
  have e : Index.origin (total w) (program (initial w))=startAt w := by
    rw [total,address,(lengths w).1];rfl
  rw [e] at h z
  dsimp only
  rw [upper _ _ _ (by
    have b := space w
    have l : u.length<w.length := by simp [w]
    change port (total w)+↑(delay u+432)≤point (startAt w) u
    unfold point
    omega)]
  exact sourcePin u v c h (quiet _) z

theorem eligible (j : Int) (w : Feed) (t : Nat) :
    update j w t=id ∨ ∃u c v,w=u++c::v ∧ t=delay u+432 := by
  induction w generalizing j t with
  | nil => exact Or.inl rfl
  | cons c w ih =>
    by_cases h : t<cost c
    · by_cases e : t=432
      · exact Or.inr ⟨[],c,w,rfl,e⟩
      exact Or.inl (by funext x;rw [update,if_pos h,if_neg e];rfl)
    rcases ih (shift j c) (t-cost c) with q|⟨u,d,v,rfl,z⟩
    · exact Or.inl (by funext x;rw [update,if_neg h,q])
    exact Or.inr ⟨c::u,d,v,rfl,by rw [delay_cons];omega⟩

theorem ordinary (w : Feed) (ok : ∀c∈w,c.p=c.a) (t : Nat) :
    live w t=run (input (initial w)) t := by
  induction t with
  | zero => exact beginAt _ _ _
  | succ t ih =>
    have e : update (startAt w) w t (live w t)=live w t := by
      rcases eligible (startAt w) w t with a|⟨u,c,v,rfl,rfl⟩
      · rw [a];rfl
      rw [selected]
      funext i
      dsimp only [set]
      split
      · rename_i r
        rw [show i=point (startAt (u++c::v)) u by omega]
        exact (ok c (by simp)).trans (physical u v c).symm
      rfl
    exact (transition _ _ _ t).trans (congrArg Rule30.step (e.trans ih))

end Rule30.Collision.Cutoff.Lace
