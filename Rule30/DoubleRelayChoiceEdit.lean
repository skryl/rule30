import Rule30.DoubleRelayChoiceBoard

/-!
Exact single-cell effects for the selector at tick 4 and its chosen
output at tick 524 of any pass. They need no simultaneous patch to
the two unary tracks or to other packet cells.
-/
namespace Rule30.Two.Choice
open Recurrent Recurrent.Line Feedback.Wall

def delay (late : Bool) : Nat := if late then 524 else 4
def site (late : Bool) : Int := if late then -168 else 72

def edit (z : Row) (n d k : Nat) (late : Bool) :=
  toggle (run z (1040*k+delay late)) (center (n-k) d+site late)

theorem isolated (z : Row) (n d k : Nat) (late : Bool) (j : Int) :
    edit z n d k late j≠run z (1040*k+delay late) j ↔ j=center (n-k) d+site late :=
  toggle_one _ _ _

private theorem clock (r : Row) (m : Nat) :
    run (place r (40+m)) 520=place (stage r false) m := by
  rw [stage_false]
  funext i
  unfold place frame
  rw [translate];congr 1;omega

private theorem changed (r : Row) (m : Nat) :
    run (toggle (run (place r (40+m)) 4) (6*↑(40+m:Nat)+72)) 516=
      place (stage r true) m := by
  have e : toggle (run (place r (40+m)) 4) (6*↑(40+m:Nat)+72)=
      place (Far.emit r true) (40+m) := by
    funext i
    unfold place Far.emit probe toggle
    rw [translate]
    simp; split <;> split <;> first | rfl | omega
  rw [e]
  funext i
  unfold stage place
  rw [translate];congr 1;omega

theorem resumed (r : Row) (n d : Nat) (late : Bool) :
    run (edit (board r (n+1) d) (n+1) d 0 late) (1040-delay late)=
      board (returned r (!late) late) n d := by
  rw [edit,Nat.mul_zero,Nat.zero_add,Nat.sub_zero,board,board,center,
    show distance (n+1) d=40+(40+distance n d) by unfold distance;omega,returned]
  cases late
  · change run (toggle (run _ 4) _) (516+520)=place (stage (stage r true) false) _
    rw [show site false=72 by rfl,run_add,changed,clock]
  change run (toggle (run _ (520+4)) (6*↑(40+(40+distance n d):Nat)+(-168))) 516=
    place (stage (stage r false) true) _
  rw [run_add,clock,show 6*↑(40+(40+distance n d):Nat)+(-168:Int)=
    6*↑(40+distance n d:Nat)+72 by omega,changed]

variable {r : Row} {x y n d : Nat} {g : Bool}

theorem Ready.reprogrammed (a : Ready r (n+1) x y g d) (late : Bool) :
    ∃ u, Ready u n (x-1) (y-1) (select x y (g ^^ !late) ^^ late) d ∧
      run (edit (board r (n+1) d) (n+1) d 0 late) (1040-delay late)=board u n d :=
  ⟨_,a.feedback _ _,resumed ..⟩

private theorem safe (a : Ready r (n+1) x y g d) (late : Bool)
    (t : Nat) (p : t<1040-delay late) :
    ¬detector.fires (run (edit (board r (n+1) d) (n+1) d 0 late) t) := by
  have c : 1040≤center (n+1) d := by
    have l := a.space.room
    rw [size] at l
    unfold center distance
    omega
  intro f
  apply a.early (t:=delay late+t) (by omega)
  rw [run_add]
  intro i
  have b : detector.start+i.val≤72 := by
    have := i.isLt
    change i.val<(List.ofFn (fun j : Fin 137 => pattern.testBit j.val)).length at this
    rw [List.length_ofFn] at this
    change -64+(i.val:Int)≤72;omega
  refine Eq.trans ?_ (f i)
  apply light_cone
  intro j _ hj
  rw [edit,Nat.mul_zero,Nat.zero_add,Nat.sub_zero,toggle,if_neg]
  cases late <;> simp [site,delay] at p ⊢ <;> omega

private theorem affected (a : Ready r (n+1) x y g d) (late : Bool) :
    accepts (x-1) (y-1) (select x y (g ^^ !late) ^^ late) ↔
      (if x=y ∨ late=true ∧ n=0 then ¬accepts x y g else accepts x y g) := by
  have := a.exactSize
  cases late
  · simp [accepts_next x y _ (by omega),accepts_flip]
  rw [Bool.not_true,Bool.xor_false,Bool.xor_true,accepts_flip,
    accepts_next x y _ (by omega)]
  have q : x-1=y-1 ↔ x=y ∨ n=0 := by omega
  simp [q]

theorem Ready.edited (a : Ready r (n+1) x y g d) (late : Bool) (t : Nat) :
    detector.fires (run (edit (board r (n+1) d) (n+1) d 0 late) t) ↔
      delay late+t=time (n+1) d ∧
      (if x=y ∨ late=true ∧ n=0 then ¬accepts x y g else accepts x y g) := by
  by_cases p : t<1040-delay late
  · exact iff_of_false (safe a late _ p) (by rw [later];omega)
  have l : delay late≤1040 := by cases late <;> decide
  rw [show t=1040-delay late+(t-(1040-delay late)) by omega,run_add,resumed,
    (a.feedback _ _).alarm,affected a,later]
  exact and_congr (by omega) Iff.rfl

/-- A changed selector persists through every unexhausted diagonal
suffix. The output bit also matters on the very last unequal pass. -/
theorem Ready.anyPass (a : Ready r n x y g d) (k : Nat) (h : k<n)
    (late : Bool) (t : Nat) :
    detector.fires (run (edit (board r n d) n d k late) t) ↔
      1040*k+delay late+t=time n d ∧
      (if x=y ∨ late=true ∧ k+1=n then ¬accepts x y g else accepts x y g) := by
  obtain ⟨b,u⟩ := a.atPass k (by omega)
  have e : n-k=n-(k+1)+1 := by omega
  rw [e] at b u
  have q : accepts (x-k) (y-k) (pointer x y g k) ↔ accepts x y g := by
    have j := a.alarm (1040*k+time (n-(k+1)+1) d)
    rw [run_add,u,b.alarm] at j
    have v : 1040*k+time (n-(k+1)+1) d=time n d := by unfold time distance;omega
    simpa only [v,eq_self_iff_true,true_and] using j
  rw [edit,run_add,u,e]
  have w := b.edited late t
  rw [edit,Nat.mul_zero,Nat.zero_add,Nat.sub_zero] at w
  rw [w,q]
  simp only [show x-k=y-k ↔ x=y by have := a.exactSize;omega,
    show n-(k+1)=0 ↔ k+1=n by omega]
  exact and_congr (by unfold time distance;omega) Iff.rfl

theorem Ready.decisive (a : Ready r n x x g d) (k : Nat) (h : k<n) (late : Bool) :
    detector.eventually (edit (board r n d) n d k late) ↔ ¬detector.eventually (board r n d) := by
  rw [a.eventually,Detector.eventually]
  constructor
  · rintro ⟨t,f⟩
    exact (if_pos (Or.inl rfl)).mp ((a.anyPass k h late t).mp f).2
  intro v
  have p : 1040*k+delay late≤time n d := by
    unfold time distance;cases late <;> simp [delay] <;> omega
  exact ⟨time n d-(1040*k+delay late),(a.anyPass k h late _).mpr
    ⟨by omega,by rw [if_pos (Or.inl rfl)];exact v⟩⟩

end Rule30.Two.Choice
