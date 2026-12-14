import Rule30.TappedData

/-!
Synchronous use of the ruler. Place one data bit at each even tap.
Odd taps synchronize the write times, leaving the data unrestricted.
Each selector is live on entry and the next entry is exactly twenty-three
local periods later, independent of the data and of the settings.
-/
namespace Rule30.Ruler.Tapped.Flow

def tick : Nat → Nat
  | 0 => 0
  | j+1 => tick j+period j*23

def fixed (x : Row) (j : Nat) := inspect (frame x (tick j)) j

def off (u : Decision) := u.delayed ^^ decide (u.setting.stride%4=1)

def field (a b : Bits) (k i : Nat) :=
  if i%2=0 then a k (i/2) else b k (i/2)

theorem even (a b : Bits) (k j : Nat) : field a b k (2*j)=a k j := by
  simp [field,show 2*j%2=0 by omega,show 2*j/2=j by omega]

theorem odd (a b : Bits) (k j : Nat) : field a b k (2*j+1)=b k j := by
  simp [field,show (2*j+1)%2=1 by omega,show (2*j+1)/2=j by omega]

def payload (k j : Nat) := phase k (address j)
def branch (k j : Nat) := (fixed (phase k) j).active
def guard (k j : Nat) := off (fixed (phase k) j)

abbrev Raw := field payload guard
abbrev Selected := field branch guard

theorem fixed_eq (k j : Nat) : fixed (phase k) j =
    command (tracks (384*k+tick j) j) := by
  rw [fixed,phase,← add,inspect_frame]

theorem shift_fixed (k j m : Nat) :
    let q := tracks (384*k+tick j) j
    fixed (phase (k+4^j*m)) j=
      ⟨q.a m,q.b m ^^ (config q).base,config q⟩ := by
  rw [fixed_eq,Nat.mul_add,Nat.add_right_comm _ _ (tick j),← Nat.mul_assoc 384 (4^j),
    ← freq,view_shift,command_later]

theorem payload_toggle (k j : Nat) : payload (k+4^j) j= !payload k j := by
  have t := literal (2*j) k
  rw [Nat.pow_mul] at t
  exact t

theorem branch_toggle (k j : Nat) : branch (k+4^j) j= !branch k j := by
  have s := shift_fixed k j 1
  rw [Nat.mul_one] at s
  rw [branch,branch,s,fixed_eq]
  let q := tracks (384*k+tick j) j
  change (q.a 1)= !(q.a 0)
  rw [show q.a 1= !q.a 0 from q.a1 0]

theorem guard_toggle (k j : Nat) : guard (k+4^j*2) j= !guard k j := by
  rw [guard,guard,shift_fixed,fixed_eq]
  let q := tracks (384*k+tick j) j
  let c := decide ((config q).stride%4=1)
  change ((q.b 2 ^^ (config q).base) ^^ c)= !((q.b 0 ^^ (config q).base) ^^ c)
  rw [show q.b 2= !q.b 0 from q.b2 0]
  cases q.b 0 <;> cases (config q).base <;> cases c <;> rfl

theorem encoded {f : Bits} (toggle : ∀ k j, f (k+4^j) j= !f k j) :
    Digital (field f guard) := by
  intro i k
  let j := i/2
  have h : i=2*j ∨ i=2*j+1 := by omega
  rcases h with a|a
  · rw [a,even,even,Nat.pow_mul]
    exact toggle k j
  rw [a,odd,odd,Nat.pow_succ,Nat.pow_mul]
  exact guard_toggle k j

theorem raw_sync : Digital Raw := encoded payload_toggle
theorem select_sync : Digital Selected := encoded branch_toggle

def pad (w : List Bool) := word (fun i => (decide (i%2=0) && bit w (i/2))) (2*w.length)
def place (f : Bits) (w : List Bool) := dial (field f guard) (pad w) (2*w.length)
def load (w : List Bool) := phase (place payload w)
def program (w : List Bool) := phase (place branch w)

theorem fit (f : Bits) (w : List Bool) : place f w<4^w.length := by
  have t := small (field f guard) (pad w) (2*w.length)
  rw [Nat.pow_mul] at t
  exact t

theorem realize {f : Bits} (d : Digital (field f guard)) (w : List Bool)
    {j : Nat} (lt : j<w.length) :
    f (place f w) j=w[j] ∧ guard (place f w) j=false := by
  have a := d.reads (pad w) (2*w.length) (2*j) (by omega)
  have b := d.reads (pad w) (2*w.length) (2*j+1) (by omega)
  rw [even,pad,bit_word _ (by omega)] at a
  rw [odd,pad,bit_word _ (by omega)] at b
  simpa [bit,place,pad,List.getElem?_eq_getElem lt,show 2*j%2=0 by omega,
    show 2*j/2=j by omega,show (2*j+1)%2=1 by omega] using And.intro a b

theorem loaded (w : List Bool) {j : Nat} (lt : j<w.length) :
    load w (address j)=w[j] := (realize raw_sync w lt).1

def OnTime (x : Row) (n : Nat) := ∀ j<n, off (fixed x j)=false

theorem on_time {f : Bits} (d : Digital (field f guard)) (w : List Bool) :
    OnTime (phase (place f w)) w.length := fun _ lt => (realize d w lt).2

theorem cost23 {k j : Nat} (h : guard k j=false) :
    (fixed (phase k) j).cost=23 := by
  let u := fixed (phase k) j
  have stride : u.setting.stride=1 ∨ u.setting.stride=3 ∨
      u.setting.stride=5 ∨ u.setting.stride=7 := by
    rw [show u=fixed (phase k) j from rfl,fixed_eq]
    exact valid _
  change (u.delayed ^^ decide (u.setting.stride%4=1))=false at h
  change u.cost=23
  unfold Decision.cost Decision.wait
  rcases stride with a|a|a|a <;> cases b : u.delayed <;> simp [a,b] at h ⊢

theorem synchronized {k n : Nat} (h : OnTime (phase k) n) {j : Nat} (le : j≤n) :
    arrival (phase k) j=tick j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [arrival,ih (by omega),duration]
    change tick j+period j*(fixed (phase k) j).cost=tick (j+1)
    rw [cost23 (h j le),tick]

theorem run_fixed {k n : Nat} (h : OnTime (phase k) n) {j : Nat} (le : j≤n) :
    issue (phase k) j = fixed (phase k) j := by
  rw [issue,state,synchronized h le];rfl

theorem runs (ops : List Bool) {j : Nat} (lt : j<ops.length) :
    (issue (program ops) j).active=ops[j] ∧
      arrival (program ops) (j+1)=tick (j+1) := by
  have s := on_time select_sync ops
  refine ⟨?_,synchronized s lt⟩
  rw [program,run_fixed s (Nat.le_of_lt lt)]
  exact (realize select_sync ops lt).1

end Rule30.Ruler.Tapped.Flow
