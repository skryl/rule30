import Rule30.BobbinLogicReturnWingsRackPrefix
import Rule30.BobbinLogicReturnAnchorKey

/-! The last gap also carries a position. If a b branch adds at
least one symbol, the first output gap is the last old interior cell's
new controller. This reveals the old width. Moreover, the input suffix
after any prefix shared with a different width must cover the entire
next terminal controller, plus all new registers. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
open Action (act below)
open HiddenTile.Ivy.Fifo (table)
set_option Elab.async false

def rear := port 0 false true ++ [1]

theorem lastGap (b : Bool) {n : Nat} {front : Bool} {f : Bool → Code} {a : Bool → Data}
    {g : Code} (h : Fits (afterGap front f) (fun b => next (f b)) a g n) :
    below (g n) (port 0 false b ++ [cursor (preceding front n)])=
      (side (preceding front n) ++ f b n) ++
        chain false (fun i => f b (n+1+i)) (a b) := by
  induction n generalizing g front f with
  | zero =>
    rw [Fits] at h
    have e := (h b).2
    simp only [next,Nat.add_comm 1] at e ⊢
    exact e
  | succ n ih =>
    rw [Fits] at h
    have k := ih (front:=false) (f:=fun b => next (f b)) h.2
    rw [show preceding false n=false by simp [preceding]] at k
    simp only [next,Nat.succ_add] at k ⊢
    exact k

private theorem lastCell (f : Code) (x : Nat) (xs : Data) :
    ∃w,chain false f (x::xs)=w ++ f xs.length := by
  induction xs generalizing f x with
  | nil =>
    exact ⟨segment false x,by rw [chain,chain,List.append_nil];rfl⟩
  | cons y ys ih =>
    obtain ⟨w,k⟩ := ih (next f) y
    refine ⟨segment false x ++ (f 0 ++ w),?_⟩
    rw [chain,k,List.append_assoc,List.append_assoc]
    rfl

variable {p : CTS.Program} {R : Nat → Nat → Code → Prop}
variable {n m t v : Nat} {g r : Code} {u w x y z : Tape}

/-- A true branch from width n+3 adds l+1 new symbols.
The final output word is at index n+2+l of the new code f. -/
def Emits (R : Nat → Nat → Code → Prop) (n : Nat) (u : Tape) :=
  ∃ t l f w,R t (n+2+l+1) f ∧ below u rear=D ++ f (n+1) ++ w ++ f (n+2+l)

theorem emitsNext (h : Orbit p R) (e : R t (n+3) g) (a : add (table p t) true≠[]) :
    ∃ l f w,R (t+1) (n+2+l+1) f ∧ below (g (n+2)) rear=D ++ f (n+1) ++ w ++ f (n+2+l) := by
  obtain ⟨f,q,s⟩ := h _ _ _ e
  rw [Fits] at q
  have k := lastGap true (front:=true) (f:=f) (g:=next g) q.2
  have i := s true
  rw [width] at i
  cases d : add (table p t) true with
  | nil => exact False.elim (a d)
  | cons x xs =>
    rw [d,List.length_cons,←Nat.add_assoc] at i
    rw [d] at k
    obtain ⟨w,c⟩ := lastCell (fun i => f true (n+1+1+i)) x xs
    rw [c,←List.append_assoc] at k
    exact ⟨xs.length,f true,w,i,k⟩

theorem emits (h : Orbit p R) (e : R t (n+3) g) (a : add (table p t) true≠[]) :
    Emits R n (g (n+2)) :=
  ⟨t+1,emitsNext h e a⟩

theorem clash (h : Orbit p R) (lt : n<m) {l j : Nat}
    (e : R t (n+2+l+1) g) (d : R v (m+2+j+1) r) :
    ¬ Aligned (D ++ g (n+1)) (D ++ r (m+1)) :=
  fun a => prefixFree h e d lt (by omega) (by omega) a.strip

theorem outputFree (h : Orbit p R) (lt : n<m) (e : Emits R n u) (d : Emits R m y) :
    ¬ Aligned (below u rear) (below y rear) := by
  obtain ⟨_,_,_,_,e,s⟩ := e
  obtain ⟨_,_,_,_,d,q⟩ := d
  rw [s,q,List.append_assoc (D ++ _),List.append_assoc (D ++ _)]
  exact fun a => clash h lt e d (a.restrict (List.prefix_append _ _) (List.prefix_append _ _))

theorem terminalFree (h : Orbit p R) (lt : n<m) (e : Emits R n u) (d : Emits R m y) :
    ¬ Aligned u y :=
  fun a => outputFree h lt e d (a.run rear)

/-- An upper bound on the size of the next right end, using the
actual suffix after a shared prefix. The first inequality makes the
test effective even when only a few descendants of z survive. -/
theorem room (h : Orbit p R) (ne : n≠m) {l : Nat} (e : R t (n+2+l+1) g)
    (q : below (x ++ z) rear=D ++ g (n+1) ++ w ++ g (n+2+l))
    (d : Emits R m y) (s : x <+: y) :
    w.length + (g (n+2+l)).length < (below z (act x rear)).length ∧
    (below z (act x rear)).length ≤ 2^32*z.length := by
  refine ⟨?_,?_⟩
  case refine_2 => simpa only [Action.length,show rear.length=32 from rfl] using Anchor.size (act x rear) z
  obtain ⟨_,_,r,w',d,k⟩ := d
  obtain ⟨v,rfl⟩ := s
  rw [below.product] at q k
  apply Classical.byContradiction
  intro small
  have len := congrArg List.length q
  simp only [List.length_append] at len
  have p : (D ++ g (n+1)).length ≤ (below x rear).length := by
    rw [List.length_append];omega
  have b : D ++ g (n+1) <+: D ++ g (n+1) ++ w ++ g (n+2+l) :=
    (List.prefix_append _ _).trans (List.prefix_append _ _)
  rw [←q] at b
  have c := (Aligned.sub b (List.prefix_append _ _) p).trans
    (List.prefix_append _ (below v (act x rear)))
  rw [k] at c
  have same := Aligned.both c ((List.prefix_append _ w').trans (List.prefix_append _ _))
  rcases Nat.lt_or_gt_of_ne ne with a|a
  · exact clash h a e d same
  exact clash h a d e same.symm

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
