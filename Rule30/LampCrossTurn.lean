import Rule30.LampCrossPath

/-!
A local test on one row announces both forthcoming writes. It uses
two wall cells and twelve data cells. The second register copy
can be omitted, since the two copies agree at each pass boundary.
-/
namespace Rule30.Quick.LampCross
open LampTwice (Output)
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 12000

def pick (x : Nat) := if qualifies x 1 then 1 else if qualifies x 2 then 2 else
  if qualifies x 3 then 3 else if qualifies x 4 then 4 else 5

def taps : List Int := [-7,-5,1,3,4,5,6,7,8,9,10,11,12,13]

/-- A finite lookup on the taps. The outputs are phase of the
first write and predicted low alarm. -/
def indicator (u : Row) (t : Nat) (q : Bool) :=
  ∃ y : Nat, y<8192 ∧ Ready y ∧ (∀ i∈taps, u i=row y i) ∧
    event y=true ∧ pick y=t ∧ mark (Quick.next y)=q

def enabled (u : Row) := ∃ t q, indicator u t q

variable {x y t n : Nat} {q : Bool} {u v : Row}

theorem localTest (p : ∀ i∈taps, u i=v i) : indicator u t q ↔ indicator v t q := by
  unfold indicator
  refine exists_congr fun y => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr ?_ Iff.rfl
  exact forall_congr' fun i => forall_congr' fun k => by rw [p i k]

theorem range (x : Nat) : 1≤pick x ∧ pick x≤5 := by
  unfold pick
  repeat' first | split | decide

theorem picked (p : event x=true) : qualifies x (pick x)=true := by
  simp only [event,Bool.or_eq_true] at p
  unfold pick
  repeat' first | split | assumption
  rcases p with (((a|a)|a)|a)|a <;> first | contradiction | assumption

theorem pick_same (p : Agree x y 13) : pick x=pick y := by
  unfold pick
  rw [sameRound p (t:=1) (by decide),sameRound p (t:=2) (by decide),
    sameRound p (t:=3) (by decide),sameRound p (t:=4) (by decide)]

private theorem complete (h : Ready x) (r : Ready y)
    (e : ∀ i∈taps, row x i=row y i) : Agree x y 13 := by
  have a : x.testBit 0=y.testBit 0 := e 1 (by decide)
  intro i l
  by_cases b : i=1
  · rw [b,h.1,r.1,a]
  have p := e (1+↑i) (by simp [taps];omega)
  rwa [row,right,right] at p

theorem visible (h : Ready x) :
    indicator (row x) t q ↔ event x=true ∧ pick x=t ∧ mark (Quick.next x)=q := by
  constructor
  · rintro ⟨y,_,r,e,f,g,k⟩
    have p := complete h r e
    have w : Agree (Quick.next x) (Quick.next y) 5 := p.sweep
    rw [same p,pick_same p,w.mark (by decide)]
    exact ⟨f,g,k⟩
  rintro ⟨f,g,k⟩
  let y := x%2^13
  have p : Agree x y 13 := Agree.truncate x 13
  have r : Agree y x 13 := fun i l => (p i l).symm
  have w : Agree (Quick.next y) (Quick.next x) 5 := r.sweep
  refine ⟨y,Nat.mod_lt _ (by decide),r.ready (by decide) h,?_,
    (same r).trans f,(pick_same r).trans g,(w.mark (by decide)).trans k⟩
  intro i l
  by_cases j : i≤0
  · rw [row,left _ _ j,left _ _ j]
  obtain ⟨z,rfl⟩ : ∃ z : Nat, i=1+↑z := ⟨(i-1).toNat,by omega⟩
  rw [row,right,right]
  exact p z (by simp [taps] at l;omega)

/-- The same lookup on any tick. It cannot mistake an intervening
row for a pass boundary. -/
theorem phase (h : Ready x) (p : indicator (run (row x) n) t q) :
    n%8=0 ∧ event (word x (n/8))=true ∧ pick (word x (n/8))=t ∧
      mark (Quick.next (word x (n/8)))=q := by
  have e : n%8=0 := by
    obtain ⟨y,_,_,d,_⟩ := p
    have a := d (-7) (by decide)
    have b := d (-5) (by decide)
    have z := h.phase (n/8) (n%8) (by omega)
    rw [show 8*(n/8)+n%8=n by omega] at z
    rw [z,left _ _ (by decide)] at a b
    have c : ∀ i : Fin 8, wall i.val 7=true → wall i.val 5=false → i.val=0 := by
      decide +kernel
    exact c ⟨n%8,by omega⟩ a b
  refine ⟨e,(visible (h.stable _)).mp ?_⟩
  rw [←h.round,show 8*(n/8)=n by omega]
  exact p

/-- Each comparison reports a high intermediate gate, a high pair,
a real NAND instruction, the low detector, the resulting copies
and the timing response. It rejoins the same class of clocks. -/
structure Turn (u : Row) (t : Nat) (q : Bool) : Prop where
  announced : indicator u t q
  limits : 1≤t ∧ t≤5
  old : run u (t-1) 6=false
  sent : run u t 6=true
  waiting : run u t 7=true
  received : run u (t+1) 7=false
  propagation : ∀ a b, send u t a 6=(!a) ∧ step (send u t a) 7=a ∧ receive u t a b 7=(a ^^ b)
  ordinary : Output (run u 7) (q=true)
  comparison : ∀ a b, Output (evaluate u t a b) ((q ^^ a ^^ b)=true)
  returns : ∀ a b, ∃ y, Pace.Active y ∧ step (evaluate u t a b)=row y

theorem turn (h : Ready x) (p : indicator (row x) t q) : Turn (row x) t q := by
  obtain ⟨z,r,m⟩ := (visible h).mp p
  have l := range x
  have f := picked z
  rw [r] at l f
  simp only [qualifies,m,Bool.and_eq_true,Bool.not_eq_true'] at f
  obtain ⟨⟨⟨⟨⟨⟨old,sent⟩,waiting⟩,tf⟩,tt⟩,uf⟩,ut⟩ := f
  have op (a b : Bool) : test (sweep x t) t q a b=true := by
    cases a <;> cases b <;> assumption
  have c (a b : Bool) : Output (evaluate (row x) t a b) ((q ^^ a ^^ b)=true) :=
    (output h l.2 (op a b)).2.2
  have d : run (row x) t 6=true := by rw [h.partial t (by omega)];exact sent
  have e : run (row x) t 7=true := by rw [h.partial t (by omega)];exact waiting
  refine ⟨p,l,?_,d,e,(relay d e false false).2.1,relay d e,table _ l.2 c,c,?_⟩
  · rw [h.partial (t-1) (by omega)]
    exact old
  intro a b
  have result := output h l.2 (op a b)
  exact ⟨_,result.2.1,result.1⟩

end Rule30.Quick.LampCross
