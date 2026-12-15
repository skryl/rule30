import Rule30.CyclicBankWrite

/-! An intrinsic six-site strobe and two alarm tests. The spatial
test looks for five zeros. The temporal test reads site 241 alone
on six consecutive ticks. This finite check considers all 272
phases and all input assignments. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

abbrev Samples := Nat → Nat → Bool

def key (f : Samples) :=
  f 0 186 && f 0 187 && f 0 188 && f 0 189 && f 0 190 && f 0 191

def clear (f : Samples) :=
  !f 0 240 && !f 0 241 && !f 0 242 && !f 0 243 && !f 0 244

def notice (f : Samples) :=
  f 0 241 && f 1 241 && !f 2 241 && !f 3 241 && f 4 241 && f 5 241

def seen (x : Row) (t : Nat) : Samples := fun u j => run x (t+u) j

def index (n q : Nat) := if q≤186 then n else n+1
def offset (q j : Nat) := if q≤186 then j-q else j+272-q
def picture (q : Nat) (a : Record) : Samples :=
  fun u j => view (q%17+u) (offset q j-u) a

def active (a : Record) := !a.present && a.high

theorem picture.valid (s : Bank) (n q u j : Nat) (lq : q<272)
    (lu : u≤5) (lj : 186≤j) (uj : j≤297) (ok : 186+u≤j) :
    seen (row s) (272*n+q) u j=picture q (s (index n q)) u j := by
  have fit : offset q j-u+2*(q%17+u)<432 := by unfold offset;split <;> omega
  have r := read s (16*n+q/17) (index n q) (q%17+u) (offset q j-u) fit
  rw [seen,picture,←r,show 17*(16*n+q/17)+(q%17+u)=272*n+q+u by omega]
  congr 1
  unfold offset index
  split <;> omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem table (q : Fin 272) (a : Record) :
    key (picture q.val a)=decide (q.val=2) ∧
    clear (picture q.val a)=(decide (q.val=4) && active a) ∧
    notice (picture q.val a)=(decide (q.val=2) && active a) := by
  cases a;decide +revert +kernel

end Rule30.CyclicBank
