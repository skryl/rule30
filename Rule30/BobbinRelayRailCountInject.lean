import Rule30.BobbinRelayRailCountPeel

/-! At a fixed width, two long unary outputs with a common incoming
profile force the first bit of the two records to agree. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Force
open RingScan Carry
set_option Elab.async false
set_option maxHeartbeats 1400000

def Same (x y : Tape) (a b l : Nat) :=
  ∀ i<l,state (passes x i) a=state (passes y i) b

def cost (w : Nat) := 5*((w-1)/2)+2

variable {x y : Tape} {a b p w l k : Nat}

theorem Same.skip (g : Same x y a b l) (s : k≤l) :
    Same (passes x k) (passes y k) a b (l-k) := by
  intro j u;rw [←passes_add,←passes_add,g _ (by omega)]

theorem Same.keep (g : Same x y a b l) (s : k≤l) :
    passes x k a=passes y k b ↔ x a=y b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [passes,passes,emitted,emitted,g k (by omega),Bool.xor_left_inj,ih (by omega)]

theorem Same.next (g : Same x y a b l) (e : x a=y b) : Same x y (a+1) (b+1) l := by
  intro i u
  have r := (g.keep (Nat.le_of_lt u)).mpr e
  rw [state,state,g _ u,r]

theorem adjacent (p : Nat) : phase p≠hot ∨ phase (p+1)≠hot := by
  have l : ∀ i : Fin 7,phase i.val≠hot ∨ phase (i.val+1)≠hot := by decide +kernel
  rw [cycle p (p%7) (by omega),cycle (p+1) (p%7+1) (by omega)]
  exact l ⟨_,by omega⟩

theorem quiet (q : Carry) (v : Bool) (h : q.next v≠hot) :
    q.bit=decide (q.next v=warm) := by
  cases q <;> cases v <;> first | rfl | contradiction

theorem prior {q : Carry} (s : state x (a+2)=q) (h : q≠hot) :
    scan x a=decide (q=warm) := by
  subst q;exact quiet _ _ h

theorem two (g : Same x y a b l) (hx : Band x (a+2) p l) (hy : Band y (b+2) p l)
    (r : 2≤l) : x a=y b := by
  rcases adjacent p with h|h
  · exact (g.keep (show 1≤l by omega)).mp
      ((prior (hx.here (by omega)) h).trans (prior (hy.here (by omega)) h).symm)
  exact (g.keep r).mp ((prior (hx 1 (by omega)) h).trans (prior (hy 1 (by omega)) h).symm)

theorem shorter (hx : Band x (a+(w+3)) p l) (u : 0<a) :
    Band (passes x 3) (a+(w+1)) p (l-5) := by
  have q := hx
  rw [show a+(w+3)=a+w-1+4 by omega] at q
  rw [show a+(w+1)=a+w-1+2 by omega]
  by_cases e : 5≤l
  · exact peel q (by omega)
  intro i v;omega

theorem first (g : Same x y a b l) (hx : Band x (a+w) p l) (hy : Band y (b+w) p l)
    (s : 0<a) (t : 0<b) (d : 0<w) (r : cost w≤l) : x a=y b := by
  induction w using Nat.strongRecOn generalizing x y l with
  | ind w ih =>
    unfold cost at r
    match w with
    | 0 => omega
    | 1 =>
      apply (g.keep (show 1≤l by omega)).mp
      change (state x (a+1)).bit=(state y (b+1)).bit
      rw [hx.here (by omega),hy.here (by omega)]
    | 2 => exact two g hx hy (by omega)
    | w+3 =>
      apply (g.keep (show 3≤l by omega)).mp
      exact ih (w+1) (by omega) (fun i u => (g.skip (show 3≤l by omega)) i (by omega))
        (shorter hx s) (shorter hy t) (by omega) (by unfold cost;omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Force
