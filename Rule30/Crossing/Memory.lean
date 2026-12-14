import Rule30.Crossing.Sweep
import Rule30.Cascade

/-!
An arbitrary finite array of independent, physically accessed memory bits.
Each channel contains a directly addressed command bit and two receiver
inputs. A first gate reads the command bit. A later moving receiver,
walking for 2m+3 turns, reads its output and executes an XOR. All
channels recur on a single autonomous trajectory with blank tails.
-/
namespace Rule30.PhaseReader.Memory
open MovingCounter

def address (m : Nat) : Int := -12*(↑m+2)
def turns (m : Nat) : Nat := 2*m+3

theorem place (m : Nat) : address m = -6*(↑(turns m)+1) := by
  unfold address turns; omega

theorem normal_address (m : Nat) : bg (address m) = true := by
  have e : address m%4 = 0 := by unfold address; omega
  simp [bg,background,e]

theorem start_phase (m : Nat) : phase (address m) = 4 := by
  unfold address phase; omega

structure Channel (x : Row) (m : Nat) (c a b : Bool) : Prop where
  mode : x (address m) = c
  tape : ∀ i, address m < i → i < 0 → x i = bg i
  receiver : Register x a b

variable {x : Row} {m : Nat} {c a b : Bool}

private def clear (x : Row) : Row := fun i => if i < 0 then bg i else x i

private theorem clear_prefix (x : Row) : Prefix (clear x) true := by
  intro i hi
  rw [clear,if_pos hi,← normal outline i hi,outline _ hi]

private theorem clear_reg (p : Register x a b) : Register (clear x) a b := by
  constructor
  · exact p.low
  · exact p.at1
  · exact p.at2
  · exact p.at3
  · exact p.high

private theorem right (h : Channel x m c a b) (t : Nat) (i : Int)
    (hi : address m < i) : front x t i = front (clear x) t i := by
  apply light_cone
  intro j lo _
  rw [clear]
  split
  · exact h.tape j (by omega) (by omega)
  · rfl

private theorem mode_value (h : Channel x m c a b) (t : Nat)
    (base : front (clear x) t (address m) = true) :
    front x t (address m) = c := by
  have neg : address m < 0 := by unfold address; omega
  cases c with
  | true =>
    rw [← base]
    apply light_cone
    intro j lo _
    have ge : address m ≤ j := by omega
    by_cases e : j=address m
    · rw [e,h.mode,clear,if_pos neg,normal_address]
    rw [clear]
    split
    · exact h.tape j (by omega) (by omega)
    · rfl
  | false =>
    have p : Rightmost x (clear x) (address m) := by
      constructor
      · rw [h.mode,clear,if_pos neg,normal_address]; decide
      · intro i gt
        rw [clear]
        split
        · exact h.tape i gt (by omega)
        · rfl
    have ne := (persistent p t).1
    rw [base] at ne
    exact Bool.eq_false_iff.mpr ne

theorem source (h : Channel x m c a b) :
    Pattern (front x 4) (address m) c := by
  have baseline (i : Nat) (hi : i ≤ 10) :
      front (clear x) 4 (address m+i) = decide (i%4 ≠ 1) := by
    have e := template (address m) i hi
    rw [start_phase] at e
    rw [← e]
    apply light_cone
    intro j _ upper
    rw [clear,if_pos (by unfold address at upper; omega)]
  intro i hi
  by_cases e : i=0
  · subst i
    simp only [Int.natCast_zero, Int.add_zero, if_true]
    apply mode_value h
    simpa using baseline 0 (by decide)
  · rw [if_neg e,right h 4 _ (by omega),baseline _ hi]

def checkpoint (x : Row) (k : Nat) := atSite (front x (4*k)) (-6*k)

theorem row (x : Row) (k : Nat) : checkpoint x k = frame x k := by
  funext i
  unfold checkpoint frame atSite front
  congr 1
  omega


/-- A site on the tape strictly between the next data-dependent mode
and the moving receiver retains the ordinary periodic background. -/
theorem before (h : Channel x m c a b) (k : Nat) (i : Int)
    (lo : address m + 6*k < i) (hi : i < 0) : checkpoint x k i = bg i := by
  have z := (orbit (clear_prefix x) (clear_reg h.receiver) k).1
  rw [← row] at z
  have e : checkpoint x k i = checkpoint (clear x) k i := right h _ _ (by omega)
  exact e.trans (normal z i hi)

theorem approaching (h : Channel x m c a b) (k : Nat) (le : k ≤ turns m) :
    Register (checkpoint x k) (iterate true (a,b) k).1 (iterate true (a,b) k).2 := by
  have p := (orbit (clear_prefix x) (clear_reg h.receiver) k).2
  rw [← row] at p
  have e (i : Int) (hi : 0 ≤ i) : checkpoint x k i = checkpoint (clear x) k i := by
    exact right h _ _ (by rw [place]; omega)
  constructor <;> rw [e _ (by decide)]
  · exact p.low
  · exact p.at1
  · exact p.at2
  · exact p.at3
  · exact p.high

theorem instruction (h : Channel x m c a b) (k : Nat) (le : k ≤ turns m) :
    Command (checkpoint x k) (if k = turns m then c else true) := by
  have p := (orbit (clear_prefix x) (clear_reg h.receiver) k).1.command
  rw [← row] at p
  have e (i : Int) (hi : -6 < i) : checkpoint x k i = checkpoint (clear x) k i := by
    exact right h _ _ (by rw [place]; omega)
  constructor
  · split
    · subst k
      have eq : -(6:Int)*turns m+(-6)=address m := by rw [place]; omega
      have u := p.mode
      unfold checkpoint atSite at u ⊢
      rw [eq] at u ⊢
      exact mode_value h _ u
    · rw [show checkpoint x k (-6)=checkpoint (clear x) k (-6) from
        right h _ _ (by rw [place]; omega)]
      exact p.mode
  all_goals rw [e _ (by decide)]
  · exact p.at5
  · exact p.at4
  · exact p.at3
  · exact p.at2
  · exact p.at1

private theorem odd (a b : Bool) (m : Nat) :
    iterate true (a,b) (turns m) = (a,b ^^ !a) := by
  have even (n : Nat) : iterate true (a,b) (2*n) = (a,b) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,iterate,iterate,ih]
      cases a <;> cases b <;> rfl
  rw [show turns m = 2*(m+1)+1 by unfold turns; omega,iterate,even]
  cases a <;> cases b <;> rfl

theorem arrival (h : Channel x m c a b) :
    let z := checkpoint x (turns m)
    Command z c ∧ Register z a (b ^^ !a) := by
  have r := approaching h (turns m) (Nat.le_refl _)
  rw [odd] at r
  exact ⟨by simpa using instruction h (turns m) (Nat.le_refl _),r⟩

theorem read (h : Channel x m c a b) :
    Register (atSite (front x (4*turns m+4)) (address m)) (a ^^ !c) b := by
  have p := (arrival h).2.act (arrival h).1
  rw [row,← frame_succ,← row] at p
  rw [checkpoint,Nat.mul_succ,show -(6:Int)*↑(turns m+1)=address m by rw [place]; omega] at p
  cases a <;> cases b <;> exact p

/-- A diagnostic flip of the earlier output propagates to the later
command and the later low bit. All guard bits and receiver inputs agree. -/
theorem transfer (h : Channel x m c a b) :
    let j := address m
    let out := front x 8
    let dt := 4*turns m-8
    let changed := front (edit out j (!c)) dt
    let reader := atSite changed (j+6)
    out j = c ∧ Command reader (!c) ∧ Register reader a (b ^^ !a) ∧
      Register (turn reader) (a ^^ c) b := by
  intro j out dt changed reader
  have lo := (source h).execute.low
  rw [← combine] at lo
  have low : out j = c := by simpa [atSite,j,out] using lo
  have diff : Rightmost (edit out j (!c)) out j := by
    constructor
    · simp [edit,low]
    · intro i gt; simp [edit,Int.ne_of_gt gt]
  have same : Rightmost changed (front x (4*turns m)) j := by
    have e : front out dt = front x (4*turns m) := by
      unfold out dt
      rw [← combine,show 8+(4*turns m-8)=4*turns m by unfold turns;omega]
    rw [← e]
    exact persistent diff dt
  have pos : j+6 = -(6:Int)*turns m := by unfold j; rw [place]; omega
  have e (i : Int) (hi : -6 < i) : reader i = checkpoint x (turns m) i := by
    unfold reader checkpoint atSite
    rw [pos]
    exact same.2 _ (by omega)
  obtain ⟨u,v⟩ := arrival h
  have r : Register reader a (b ^^ !a) := by
    constructor <;> rw [e _ (by decide)]
    · exact v.low
    · exact v.at1
    · exact v.at2
    · exact v.at3
    · exact v.high
  have q : Command reader (!c) := by
    constructor
    · have z := u.mode
      unfold checkpoint atSite at z
      rw [← pos,show j+6+(-6)=j by omega] at z
      unfold reader atSite
      rw [show j+6+(-6)=j by omega,← z]
      exact (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ same.1
    all_goals rw [e _ (by decide)]
    · exact u.at5
    · exact u.at4
    · exact u.at3
    · exact u.at2
    · exact u.at1
  exact ⟨low,q,r,by cases a <;> cases b <;> cases c <;> exact r.act q⟩


structure Data where
  origin : Bool
  mode : Bool
  low : Bool
  high : Bool

def pitch (m : Nat) := 12*(m+2)+12

def start (m i : Nat) : Int := -↑(pitch m*i)

def cells (m : Nat) (v : Data) (j : Int) :=
  if j=address m then v.mode else if j=address m-6 then v.origin else if j=0 then v.low else if j=4 then v.high else bg j

def array (m n : Nat) (values : Nat → Data) : Row := fun y =>
  let i := (4-y).toNat / pitch m
  if y ≤ 4 ∧ i < n then cells m (values i) (y-start m i) else false

private theorem slot {i : Nat} (m : Nat) (j : Int)
    (lo : address m - 6 ≤ j) (hi : j ≤ 4) :
    (4-(start m i + j)).toNat / pitch m = i := by
  have pos : 0 < pitch m := by unfold pitch; omega
  have bound : ↑(pitch m) = -address m + 12 := by unfold pitch address; omega
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]
    unfold start
    omega
  · rw [Nat.mul_comm,Nat.mul_succ]
    unfold start
    omega

theorem layout (m n i : Nat) (values : Nat → Data) (lt : i < n) (j : Int)
    (lo : address m - 6 ≤ j) (hi : j ≤ 4) :
    array m n values (start m i + j) = cells m (values i) j := by
  unfold array
  rw [slot m j lo hi, if_pos (And.intro (by unfold start;omega) lt)]
  rw [show start m i+j-start m i=j by omega]

theorem blank (m n : Nat) (values : Nat → Data) (j : Int)
    (outside : j ≤ 4-↑(pitch m*n) ∨ 4 < j) : array m n values j = false := by
  have pos : 0 < pitch m := by unfold pitch; omega
  unfold array
  dsimp only
  split
  · rename_i h
    have le : n ≤ (4-j).toNat / pitch m := by
      apply (Nat.le_div_iff_mul_le pos).mpr
      rw [Nat.mul_comm]
      omega
    omega
  · rfl

/-- All channels share one return period. This bound is conservative. -/
def period (m n : Nat) := 2^(pitch m*n)

private theorem repeats {m n : Nat} (values : Nat → Data) (q : Nat)
    (j : Int) (inside : 4-↑(pitch m*n) < j) :
    front (array m n values) (period m n*q) j = array m n values j := by
  induction q with
  | zero => simp [front,run]
  | succ q ih =>
    rw [Nat.mul_succ,← ih]
    have e := Cascade.prefix_period (array m n values) 4
      (fun i hi => blank _ _ _ i (Or.inr hi)) (pitch m*n) (period m n*q)
      (4-j) (by omega)
    unfold Cascade.frame at e
    unfold front period
    unfold period at e
    rw [show (4:Int)+↑(2^(pitch m*n)*q+2^(pitch m*n):Nat)-(4-j)
        = j+↑(2^(pitch m*n)*q+2^(pitch m*n):Nat) by omega,
      show (4:Int)+↑(2^(pitch m*n)*q:Nat)-(4-j)
        = j+↑(2^(pitch m*n)*q:Nat) by omega] at e
    exact e

def launch (m n i q : Nat) (values : Nat → Data) :=
  atSite (front (array m n values) (period m n*q)) (start m i)

theorem launch_cells (m n i q : Nat) (values : Nat → Data) (lt : i < n)
    (j : Int) (lo : address m-6 ≤ j) (hi : j ≤ 4) :
    launch m n i q values j = cells m (values i) j := by
  have size : -address m+12=↑(pitch m) := by unfold pitch address; omega
  have room := Nat.mul_le_mul_left (pitch m) lt
  rw [Nat.mul_succ] at room
  unfold launch atSite
  rw [repeats values q _ (by unfold start; omega)]
  exact layout m n i values lt j lo hi

theorem bank (m n i q : Nat) (values : Nat → Data) (lt : i < n) :
    Channel (launch m n i q values) m (values i).mode (values i).low (values i).high := by
  have eq := launch_cells m n i q values lt
  constructor
  · rw [eq _ (by omega) (by unfold address;omega)]
    simp [cells]
  · intro j lo hi
    rw [eq _ (by omega) (by omega)]
    simp [cells,show j ≠ address m by omega,show j ≠ address m - 6 by omega,
      show j ≠ 0 by omega,show j ≠ 4 by omega]
  · constructor <;> rw [eq _ (by unfold address;omega) (by decide)]
    all_goals simp [cells,show address m < 0 by unfold address;omega,
      show (0:Int) ≠ address m by unfold address;omega,
      show (1:Int) ≠ address m by unfold address;omega,
      show (2:Int) ≠ address m by unfold address;omega,
      show (3:Int) ≠ address m by unfold address;omega,
      show (4:Int) ≠ address m by unfold address;omega,bg,background]
    all_goals unfold address <;> omega

theorem time_order (m n : Nat) (nonempty : 0 < n) :
    8 < 4*turns m ∧ 4*turns m+4 < period m n := by
  have big : pitch m ≤ pitch m*n := Nat.le_mul_of_pos_right _ nonempty
  have := Nat.lt_two_pow_self (n:=pitch m*n)
  unfold pitch at big
  unfold turns period
  unfold pitch at *
  omega

theorem local_front (x : Row) (s : Int) (t d : Nat) (j : Int) :
    front (atSite (front x t) s) d j =
      run x (t+d) (s+j+↑(t+d)) := by
  rw [show front (atSite (front x t) s) d j = front (front x t) d (s+j) by
    unfold front
    rw [shift,Int.add_assoc], ← combine]
  rfl

/-- Actual physical sites on the one global orbit, for all programmed
channels and all repetitions. The source output is read back by the
later moving receiver, whose high input is also recovered. -/
theorem samples (m n i q : Nat) (values : Nat → Data) (lt : i < n) :
    let x := array m n values
    let s := start m i + address m
    let t := period m n*q
    let u := t+4*turns m
    let v := values i
    run x (t+8) (s+↑(t+8)) = v.mode ∧
    run x u (s+↑u) = v.mode ∧
    run x (u+4) (s+↑(u+4)) = (v.low ^^ !v.mode) ∧
    run x (u+4) (s+↑(u+4)+4) = v.high := by
  intro x s t u v
  have h := bank m n i q values lt
  have first := (source h).execute.low
  rw [← combine,atSite,Int.add_zero,launch,local_front] at first
  have second := (arrival h).1.mode
  rw [checkpoint,atSite,show -(6:Int)*turns m+(-6)=address m by rw [place];omega,
    launch,local_front] at second
  have third := (read h).low
  have fourth := (read h).high
  rw [atSite,Int.add_zero,launch,local_front,← Nat.add_assoc] at third
  rw [atSite,launch,local_front,← Nat.add_assoc] at fourth
  rw [show start m i+(address m+4)+↑(period m n*q+4*turns m+4) =
      start m i+address m+↑(period m n*q+4*turns m+4)+4 by omega] at fourth
  exact ⟨first,second,third,fourth⟩

end Rule30.PhaseReader.Memory
