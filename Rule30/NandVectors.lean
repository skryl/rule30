import Rule30.NandTogether

/-!
One joint intervention, changing all the first sweep's outputs
at once. A later joint intervention changes all the second
controls at once. Every second write uses the two corresponding
values. The resulting whole vector supplies the third sweep.
-/
namespace Rule30.NandPair.Sweep.Array
open Pulse BlockReturn Packet
open Forward (put)
open Forward.Cert (edited edit)

set_option maxRecDepth 15000

def scatter (r : Row) (off : Int) (u : Nat → Bool) : Nat → Row
  | 0 => put r (address 0+off) (u 0)
  | k+1 => put (scatter r off u k) (address (k+1)+off) (u (k+1))

variable {i k n m : Nat} {off : Int} {r : Row}

theorem untouched (h : ∀ j ≤ m, k ≠ j) (a : Int)
    (lo : address k ≤ a) (hi : a ≤ address k+42)
    (hl : 0 ≤ off) (hu : off ≤ 42) (u : Nat → Bool) :
    scatter r off u m a = r a := by
  have other (j : Nat) (ne : k≠j) : a ≠ address j+off := by
    by_cases e : k<j
    · have := spacing e;omega
    have := spacing (by omega : j<k);omega
  induction m with
  | zero => rw [scatter,put,if_neg (other _ (h _ (by omega)))]
  | succ m ih =>
    rw [scatter,put,if_neg (other _ (h _ (by omega)))]
    exact ih (fun j hj => h _ (by omega))

theorem local_edit (le : i ≤ m) (a : Int) (lo : address i ≤ a) (hi : a ≤ address i+42)
    (hl : 0 ≤ off) (hu : off ≤ 42) (u : Nat → Bool) :
    scatter r off u m a = put r (address i+off) (u i) a := by
  induction m with
  | zero => rw [show i=0 by omega,scatter]
  | succ m ih =>
    by_cases eq : i=m+1
    · subst i
      rw [scatter,put,put,untouched (by omega : ∀ j ≤ m, m+1≠j) a lo hi hl hu]
    have := spacing (by omega : i<m+1)
    rw [scatter,put,if_neg (by omega)]
    exact ih (by omega)

theorem scatter_blank (h : Blank r (3:Nat)) (hu : off ≤ 42) (u : Nat → Bool) (m : Nat) :
    Blank (scatter r off u m) (3:Nat) := by
  have lt (k : Nat) : address k+off < 3 := by unfold address left;omega
  induction m with
  | zero =>
    intro j hj
    have := lt 0
    rw [scatter,put,if_neg (by omega),h _ hj]
  | succ m ih =>
    intro j hj
    have := lt (m+1)
    rw [scatter,put,if_neg (by omega),ih _ hj]

theorem repeat_at (h : Blank r (3:Nat)) (le : i ≤ n) (j : Int) (hj : address i ≤ j)
    (t : Nat) : cell r (span (loc n)+t) j = cell r t j := by
  have e := loc_le le
  have bound : -(↑(252+466*loc n:Nat):Int) ≤ j := by unfold address left at hj;omega
  have g (k : Nat) : cell r (t+k*period (loc n)) j = cell r t j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,period,periodic h _ _ _ bound]
      exact ih
  rw [Nat.add_comm]
  exact g _

def firstEdits (m n : Nat) (f : Nat → Slot) (u : Nat → Bool) :=
  scatter (cell (tape m f) (date n 0+160)) 0 u m

def controlRow (m n : Nat) (f : Nat → Slot) (u : Nat → Bool) :=
  cell (firstEdits m n f u) (span (loc n)+14)

def controls (m n : Nat) (f : Nat → Slot) (u c : Nat → Bool) :=
  scatter (controlRow m n f u) 3 c m

theorem support (f : Nat → Slot) (u : Nat → Bool) (m n : Nat) :
    Blank (firstEdits m n f u) (3:Nat) :=
  scatter_blank (Pulse.front (Sweep.blank (code m f) true) _) (by decide) _ _

theorem second_window (f : Nat → Slot) (u : Nat → Bool) (hi : i ≤ m) (hn : m ≤ n) :
    let a := address i
    let x := !(f i).first
    let y := (f i).data
    let z := !(f i).second
    Has (controlRow m n f u) a 11 (edit (Replay.context x y z) 0 (!(u i))) := by
  intro a x y z
  let r := tape m f
  let t := date n 0+160
  let b := cell r t
  have h := visit (code m f) true (Nat.le_trans hi hn) 0
  have e := initialized f hi
  rw [e.1,e.2] at h
  have ctx : Has (cell r (t+14)) a 11 (Replay.context x y z) := h.window
  have point (j : Int) (lo : a ≤ j) (up : j ≤ a+10) :
      controlRow m n f u j = replace r a t (u i) (t+14) j := by
    rw [controlRow,repeat_at (support _ _ _ _) (Nat.le_trans hi hn) j lo,
      replace,Nat.add_sub_cancel_left]
    apply light_cone
    intro k kl kh
    have g := local_edit (r:=b) hi k (by unfold a at lo;omega) (by unfold a at up;omega)
      (by decide : (0:Int)≤0) (by decide) u
    rw [Int.add_zero] at g
    exact g
  have change := effect r a (u i) (by omega : t ≤ t+14)
  have original : cell r t a = one x y := h.writes.1
  have second : cell r (t+14) a = !one x y := h.controls.1
  have low := change.2
  rw [original,second,show ∀ b c : Bool, (b ^^ c ^^ !c) = !b by decide] at low
  have w := edited ctx 0 (!(u i))
  rw [Int.natCast_zero,Int.add_zero] at w
  intro j hj
  rw [w _ hj,point _ (by omega) (by omega)]
  by_cases eq : j=0
  · subst j;simp [put,low]
  rw [put,if_neg (by omega),change.1 _ (by omega)]

/-- Both vectors are changed in their entirety. The second
sweep uses every changed result and every changed command.
The full vector of new answers survives until the third sweep. -/
theorem all_changes (f : Nat → Slot) (u c : Nat → Bool) (hi : i ≤ m) (hn : m ≤ n) :
    let a := address i
    let r := firstEdits m n f u
    let s := controlRow m n f u
    let v := controls m n f u c
    let g := span (loc n)
    r a = u i ∧ cell r g a = u i ∧
    s a = !(u i) ∧ s (a+3) = (f i).second ∧
    v (a+3) = c i ∧
    cell v 5 a = (u i ^^ c i) ∧ cell v (g+5) a = (u i ^^ c i) := by
  intro a r s v g
  have own : r a = u i := by
    unfold r firstEdits
    rw [local_edit hi a (Int.le_refl _) (by unfold a;omega) (by decide) (by decide)]
    simp [put,a]
  have sup : Blank r (3:Nat) := support f u m n
  have again : cell r g a = u i := by
    have e := repeat_at sup (Nat.le_trans hi hn) a (Int.le_refl _) 0
    simpa [own,g] using e
  have w := second_window f u hi hn
  have lo : s a = !(u i) := by
    unfold s a
    have e := w 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at e
    rw [← e,edit]
    split
    · assumption
    rename_i ne
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    exact (show ∀ b d : Bool, b≠d → (b ^^ decide (0=0))=d by decide) _ _ ne
  have orig : s (a+3) = (f i).second := by
    unfold s a
    have e := w 3 (by decide)
    rw [show ↑(3:Nat) = (3:Int) by rfl] at e
    rw [← e,edit]
    split <;> simp [Nat.testBit_xor,Nat.testBit_two_pow,(Replay.raw _ _ _).2,show Nat.testBit 1 3=false by decide]
  have local_ (j : Int) (jl : a ≤ j) (jh : j ≤ a+10) :
      v j = put s (a+3) (c i) j :=
    local_edit hi _ jl (by unfold a at jh;omega) (by decide) (by decide) _
  have command : v (a+3) = c i := by rw [local_ _ (by omega) (by omega),put,if_pos rfl]
  have output : cell v 5 a = (u i ^^ c i) := by
    have same : cell v 5 a = cell (put s (a+3) (c i)) 5 a := by
      apply light_cone
      intro j jl jh
      exact local_ _ jl (by omega)
    have result := (edited w 3 (c i)).after (m:=1) 5 (by decide) 0 (by decide)
    rw [Replay.change,Bool.not_not,Int.natCast_zero,Int.add_zero] at result
    exact same.trans result.symm
  have sv : Blank v (3:Nat) := scatter_blank (Pulse.front sup _) (by decide) _ _
  exact ⟨own,again,lo,orig,command,output,
    (repeat_at sv (Nat.le_trans hi hn) a (Int.le_refl _) 5).trans output⟩

end Rule30.NandPair.Sweep.Array
