import Rule30.LampStopCarrier29RailLockChain

/-! An arbitrary-length extension of the local certificate.
The finite lookahead bound is uniform over absolute time, position,
the unused initial cells and the length of the strip. -/
namespace Rule30.LampStop.Carrier29.RailLock
set_option Elab.async false

open Ruler (frame)

variable {x y : Row} {i j : Int} {s : Face} {w d m z : Nat}

theorem noReturn (check : track 293 rail first=true)
    (q : Seen x i first) (c : Strip x i w) : ¬Short x (i-↑w) := by
  induction w using Nat.strongRecOn generalizing x i with
  | ind w ih =>
    rcases follow check q c with ⟨_,h⟩|⟨l,_,f⟩
    · exact h
    intro h
    have u := ih (w-293) (by omega) (align f) ((c.suffix l).after 49)
    rw [show i-↑(293:Nat)-↑(w-293:Nat)=i-↑w by omega] at u
    exact u (h.after 49)

theorem forced (check : track 293 rail first=true)
    (q : Seen x i first) (c : Strip x i w) (l : 884≤w) :
    Word x i 293 rail ∧ Seen x (i-293) rotated := by
  rcases follow check q c with ⟨_,_⟩|⟨_,h,f⟩
  · omega
  exact ⟨h,f⟩

theorem Strip.atRay (c : Strip x i w) (a : 0<m) (b : m≤w) : Cyclic x (i-↑m) := by
  rw [show i-↑m=i-1-↑(m-1:Nat) by omega]
  exact c _ (by omega)

theorem joint (p : Seen x i s) (q : Seen y j s) (a : Strip x i w) (b : Strip y j w)
    (u : Word x i d z) (v : Word y j d z) (r : m≤d) (l : m≤w) :
    ∃s',Seen x (i-↑m) s' ∧ Seen y (j-↑m) s' := by
  induction m with
  | zero => exact ⟨s,by simpa,by simpa⟩
  | succ m ih =>
    obtain ⟨s',p',q'⟩ := ih (by omega) (by omega)
    have ax := a m (by omega)
    have by' := b m (by omega)
    rw [show i-1-↑m=i-↑m-1 by omega] at ax
    rw [show j-1-↑m=j-↑m-1 by omega] at by'
    have f := p'.output ax
    have g := q'.output by'
    have eq : x (i-↑m-1)=y (j-↑m-1) := by
      rw [show i-↑m-1=i-1-↑m by omega,show j-↑m-1=j-1-↑m by omega,
        u m (by omega),v m (by omega)]
    rw [eq] at f
    rw [show i-↑(m+1:Nat)=i-↑m-1 by omega,show j-↑(m+1:Nat)=j-↑m-1 by omega]
    exact ⟨_,f,g⟩

theorem agree (check : track 293 rail first=true)
    (p : Seen x i first) (q : Seen y j first) (a : Strip x i w) (b : Strip y j w)
    (l : m+883≤w) (t : Nat) :
    frame x t (i-↑m)=frame y t (j-↑m) := by
  induction m using Nat.strongRecOn generalizing w x y i j t with
  | ind m ih =>
    by_cases g : m=0
    · subst m
      rw [show i-↑(0:Nat)=i by omega,show j-↑(0:Nat)=j by omega]
      exact congrArg Prod.fst ((p.shows t).trans (q.shows t).symm)
    obtain ⟨u,r⟩ := forced check p a (by omega)
    obtain ⟨v,s'⟩ := forced check q b (by omega)
    by_cases e : m≤293
    · obtain ⟨_,c,d⟩ := joint p q a b u v e (by omega)
      exact congrArg Prod.fst ((c.shows t).trans (d.shows t).symm)
    have h := ih (m-293) (by omega) (align r) (align s')
      ((a.suffix (t:=293) (by omega)).after 49) ((b.suffix (t:=293) (by omega)).after 49)
      (by omega) (t+9)
    rw [←Ruler.add,←Ruler.add,show 49+(t+9)=t+58 by omega,
      show i-293-↑(m-293:Nat)=i-↑m by omega,show j-293-↑(m-293:Nat)=j-↑m by omega,
      a.atRay (m:=m) (by omega) (by omega),b.atRay (m:=m) (by omega) (by omega)] at h
    exact h

end Rule30.LampStop.Carrier29.RailLock
