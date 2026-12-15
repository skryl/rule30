import Rule30.ForwardLoomBarrierEarly

/-! The long field below the release pin gives a local lower
bound for Queue taps. A dyadic period cannot be a period of its
34-phase idle pair. Only a prefix of the field is needed. -/
namespace Rule30.ForwardLoom.Barrier
open HiddenTile Weave
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

theorem cut (bs : List Block) (s : Bool) (N : Nat) (h : N≤time bs s) :
    ∃ u v,bs=u++v ∧ N≤time u s ∧ width u≤2*N+2190 := by
  induction bs generalizing s N with
  | nil =>
    rw [time] at h
    exact ⟨[],[],rfl,h,by rw [width];omega⟩
  | cons b bs ih =>
    rw [time] at h
    by_cases q : N≤delay b s
    · refine ⟨[b],bs,rfl,?_,?_⟩
      · rw [time,time];omega
      rw [width,width]
      cases b <;> simp [span] <;> omega
    obtain ⟨u,v,a,l,r⟩ := ih (shift b s) (N-delay b s) (by omega)
    have g : span b≤2*delay b s := by cases b <;> cases s <;> decide
    exact ⟨b::u,v,by rw [a,List.cons_append],by rw [time];omega,by rw [width];omega⟩

theorem part {x : Row} {j : Int} {p : Nat} {u v : List Block}
    (h : Cold x j p (u++v)) : Cold x j p u := by
  induction u generalizing j p with
  | nil => trivial
  | cons b u ih =>
    rw [List.cons_append,Cold] at h
    exact ⟨h.1,ih h.2⟩

private theorem unique : ∀ d : Fin 34,(∀ t : Fin 34,pair (t.val+d.val)=pair t.val) → d.val=0 := by
  decide +kernel

theorem asymmetric (q : Nat) : 2^q%17≠0 := by
  induction q with
  | zero => decide
  | succ q ih => rw [Nat.pow_succ];omega

theorem differs (p q : Nat) : ¬∀ t<68,pair (p+(2^q+t))=pair (p+t) := by
  intro h
  have z := unique ⟨2^q%34,by omega⟩ (by
    intro t
    have e := h (34+t.val-p%34) (by omega)
    dsimp only
    rw [pair,pair,show (p+(2^q+(34+t.val-p%34)))%34=(t.val+2^q%34)%34 by omega,
      show (p+(34+t.val-p%34))%34=t.val%34 by omega] at e
    exact e)
  have := asymmetric q
  change 2^q%34=0 at z
  omega

theorem lower {x : Row} {p j : Int} {q : Nat} {bs : List Block}
    (h : Loaded x j bs) (r : Rightmost (frame x (2^q)) x p) (l : 2^q≤time bs (x (j+957))) :
    j≤p+2*↑(2^q:Nat)+2190 := by
  obtain ⟨u,v,f,a,d⟩ := cut bs (x (j+957)) (2^q) l
  rw [f] at h
  have c : Loaded x j u := ⟨part h.1,h.2⟩
  have w : 699≤wait (x (j+957)) := by cases x (j+957) <;> decide
  apply Int.le_of_not_gt
  intro b
  apply differs (17+offset u) q
  intro t g
  have e := c.idle rfl (t:=2^q+t) (by unfold duration;omega)
  have k := c.idle rfl (t:=t) (by unfold duration;omega)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases y : i<2
  · rw [←e i y,←k i y,Ruler.add]
    exact Ruler.same (a:=p+1) (fun z z0 => r.2 z (by omega)) _ _ (by omega)

  have z (u : Nat) : pair u<2^i :=
    Nat.lt_of_lt_of_le (by exact Nat.mod_lt _ (by decide : 0<4) : pair u<2^2)
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow (z _),Nat.testBit_lt_two_pow (z _)]

theorem elapsed (s : Balance.Station) (a : Bool) :
    s.reserve≤time (Scale.wire s.tape s.threshold) a := by
  have e := (Scale.timing s.tape (3*s.threshold) a).2
  have g : wait a≤725 := by cases a <;> decide
  rw [duration] at e
  have l : s.reserve≤s.threshold := by unfold Balance.Station.threshold;omega
  unfold Scale.wire
  omega

theorem moved (c : Clock) (t q : Nat) :
    Rightmost (frame (run c.x t) (c.P*2^q)) (run c.x t) (c.tap q+↑t) := by
  have z := Ruler.front (c.change q) t
  rw [Clock.row,←Ruler.add,Nat.add_comm] at z
  constructor
  · have e := z.1
    rw [frame,frame] at e
    rw [frame,←run_add,Int.add_assoc,←Int.natCast_add]
    exact e
  intro i hi
  have e := z.2 (i-↑t) (by omega)
  rw [frame,frame,Int.sub_add_cancel,
    show i-↑t+↑(t+c.P*2^q:Nat)=i+↑(c.P*2^q:Nat) by omega] at e
  rw [frame,←run_add];exact e

theorem location {s : Balance.Station} {c : Clock} {q r : Nat}
    (h : Balance.Setup (run c.x s.ticks) s.tape s.threshold)
    (p : c.P=2^r) (l : c.P*2^q≤s.reserve) :
    s.point≤c.tap q+↑s.ticks+2*↑(c.P*2^q:Nat)+3147 := by
  have f := moved c s.ticks q
  have g := elapsed s (run c.x s.ticks (Scale.start s.tape+957))
  rw [p,←Nat.pow_add] at l f ⊢
  have a := lower h.1 f (Nat.le_trans l g)
  unfold Balance.Station.point Scale.pin
  omega

end Rule30.ForwardLoom.Barrier
