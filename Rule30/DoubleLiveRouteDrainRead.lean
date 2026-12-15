import Rule30.DoubleLiveRouteDrain

/-!
Read a complete configuration from the physical row, including on the
extra-decrement path, at the halt, and after rejection. A supplied
bound for the left tail gives finite search fuel for both registers.
The readout uses packed finite cones and no instruction history.
-/
namespace Rule30.Two.Drain
open Double.Live

private def packed (z : Row) (r : Nat) :=
  Watched.pack (List.ofFn fun i : Fin (2*r+1) => z (↑i.val-↑r))

private def forward (w : Nat) : Nat → Nat
  | 0 => w
  | n+1 =>
    let u := forward w n
    u ^^^ ((u >>> 1) ||| (u >>> 2))

private theorem forward_bit (z : Row) (r n i : Nat) (l : i+2*n≤2*r) :
    (forward (packed z r) n).testBit i=run z n (↑i+↑n-↑r) := by
  induction n generalizing i with
  | zero =>
    rw [forward,packed,Watched.pack_bit,List.getElem?_eq_getElem
      (by rw [List.length_ofFn];omega)]
    simp only [List.getElem_ofFn,Option.getD_some,run,Int.natCast_zero,Int.add_zero]
  | succ n ih =>
    simp only [forward,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]
    rw [ih _ (by omega),ih _ (by omega),ih _ (by omega),run,Rule30.step,localRule]
    congr 2 <;> first | omega | (congr 1;omega)

private def low (z : Row) (t : Nat) := !(forward (packed z t) t).testBit 0

private theorem low_eq (z : Row) (t : Nat) : low z t=(!run z t 0) := by
  rw [low,forward_bit z t t 0 (by omega),show (↑(0:Nat):Int)+↑t-↑t=0 by omega]

private theorem low_run (z : Row) (t k : Nat) : low (run z t) k=low z (t+k) := by
  rw [low_eq,low_eq,run_add]

def xProbe (pc : PC) (z : Row) (k : Nat) :=
  match pc with
  | .loop | .sink => low z (256*k+121)
  | .test | .gate => if k=0 then z 1 else low z (256*k-1)
  | .extra => low z (256*k+249)
  | .stop => low z (256*k+254)

def yProbe (pc : PC) (z : Row) (k : Nat) :=
  match pc with
  | .loop | .extra => low z (128*k+187)
  | .test => low z (128*k+193)
  | .gate | .stop | .sink => false

variable {z : Row} {i j : Nat} {b c : Train} {s r : Config PC}

private theorem x_at (h : Fits z (xs i) c) (k : Nat) :
    low z (256*k+121)=decide (k<i) := by
  rw [low_eq,h.emit,show 256*k+121=64*(4*k+1)+57 by omega,level_b,Bool.not_not]
  simp [xs,Nat.mul_add_mod,Nat.mul_add_div (m:=4) (by decide)]

private theorem y_at (h : Fits z b (ys j)) (k : Nat) :
    low z (128*k+187)=decide (k<j) := by
  rw [low_eq,h.emit,show 128*k+187=64*(2*k+2)+59 by omega,level_c,Bool.not_not]
  simp only [ys,unary,show (2*k+2)/2≤j ↔ k<j by omega]

private theorem first_x (h : Ready i j z) (k : Nat) :
    (if k=0 then run z 122 1 else low (run z 122) (256*k-1))=decide (k<i) := by
  split
  · subst k;exact h.xMore
  rw [low_run,show 122+(256*k-1)=256*k+121 by omega,x_at h.1]

theorem x_read (h : Rel s z) (k : Nat) : xProbe s.pc z k=decide (k<s.x) := by
  cases h with
  | loop h => exact x_at h.1 k
  | test h => exact first_x h k
  | gate h => exact first_x h k
  | extra h =>
    simp only [xProbe,low_run,show 128+(256*k+249)=256*(k+1)+121 by omega,
      x_at h.1,Nat.add_lt_add_iff_right]
  | sink h => exact x_at h k
  | stop h =>
    simp only [xProbe,low_run,show 123+(256*k+254)=256*(k+1)+121 by omega,
      x_at h.1,Nat.add_lt_add_iff_right]

theorem y_read (h : Rel s z) (k : Nat) : yProbe s.pc z k=decide (k<s.y) := by
  cases h with
  | loop h => exact y_at h.1 k
  | test h =>
    simp only [yProbe,low_run,show 122+(128*k+193)=128*(k+1)+187 by omega,
      y_at h.1,Nat.add_lt_add_iff_right]
  | extra h => exact y_at h.middle k
  | _ => simp [yProbe]

private def scan (a : Train) (start : Nat) : Nat → Nat
  | 0 => start
  | fuel+1 => if a start then scan a (start+1) fuel else start

private theorem count_exact (a : Train) (n fuel : Nat) (l : n≤fuel)
    (e : ∀ k, a k=decide (k<n)) : scan a 0 fuel=n := by
  have f (start t : Nat) (s : start≤n) (u : n≤start+t) : scan a start t=n := by
    induction t generalizing start with
    | zero => rw [scan];omega
    | succ t ih =>
      rw [scan,e]
      split
      · rename_i h
        rw [decide_eq_true_eq] at h
        exact ih _ (by omega) (by omega)
      rename_i h
      rw [decide_eq_true_eq] at h
      omega
  exact f 0 fuel (by omega) (by omega)

/-- A computable decoder from the current row and a common search bound. -/
def read (z : Row) (fuel : Nat) : Config PC :=
  let pc := control z
  ⟨pc,scan (xProbe pc z) 0 fuel,scan (yProbe pc z) 0 fuel⟩

theorem read_eq (h : Rel s z) (fuel : Nat) (a : s.x≤fuel) (b : s.y≤fuel) :
    read z fuel=s := by
  simp only [read,label h,count_exact _ _ _ a (x_read h),count_exact _ _ _ b (y_read h)]

theorem unique (h : Rel s z) (f : Rel r z) : s=r := by
  let bound := s.x+s.y+r.x+r.y
  exact (read_eq h bound (by unfold bound;omega) (by unfold bound;omega)).symm.trans
    (read_eq f bound (by unfold bound;omega) (by unfold bound;omega))

/-- No bound on the counters is needed if the western tail is given.
A pin at −2u reaches the origin in at most 9u ticks. -/
theorem decode (h : Rel s z) (u : Nat) (a : Plan.Pinned.Alternating z (-2*↑u)) :
    read z (9*u+1)=s := by
  have p := Plan.Pinned.spread (Plan.Pinned.pin_of_alternating a) u
  rw [show -2*↑u+2*↑u=(0:Int) by omega] at p
  have off (t : Nat) (l : 9*u≤t) : low z t=false := by
    rw [low_eq,show t=9*u+(t-9*u) by omega,run_add,p];rfl
  have x : xProbe s.pc z (9*u+1)=false := by
    cases s.pc <;> simp only [xProbe,if_neg (show 9*u+1≠0 by omega)] <;>
      exact off _ (by omega)
  have y : yProbe s.pc z (9*u+1)=false := by
    cases s.pc <;> simp only [yProbe] <;> exact off _ (by omega)
  rw [x_read h,decide_eq_false_iff_not] at x
  rw [y_read h,decide_eq_false_iff_not] at y
  exact read_eq h _ (by omega) (by omega)

end Rule30.Two.Drain
