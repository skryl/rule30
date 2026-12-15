import Rule30.CompassBellApertureSevenHarbor
/-!
A profile of the binary Well scanner that follows Harbor itself.
The tagged western block transports a finite sequence of clock
corrections. After exhaustion, all later corrections are zero.
The isolated digit at index 2 is physical site 3.
-/
namespace Rule30.Watched.Control.Seven.Edge.Quay
open Well (Profile Engine Time Token Tape datum marked parts cells copyTo Via)
open Scan (Digit binary bit tag)

def phase (t : Nat) : Time := ⟨15+t%15,by omega⟩
def next (t : Time) : Time := if t.val=29 then 15 else t+1

theorem move (t : Nat) : next (phase t)=phase (t+1) := by
  rw [next]
  split
  · rename_i h
    apply Fin.ext
    change 15=15+(t+1)%15
    simp only [phase] at h
    omega
  rename_i h
  apply Fin.ext
  rw [Fin.val_add,show (1:Time).val=1 by rfl]
  simp only [phase] at h ⊢
  omega

theorem update (t : Nat) : Harbor.clock ((phase t).val+1)=Harbor.clock (t+1) := by
  simp only [phase,Harbor.clock,show (15+t%15+1)%15=(t+1)%15 by omega]

/-- A one-bit shift register. The leading flag is replaced by
`fill` of itself. The last flag and phase determine site zero. -/
structure Driver where
  fill : Bool → Bool
  issue : Time → Bool → Bool

def correcting : Driver := ⟨fun _ => false,fun t a => a ^^ Harbor.clock (t.val+1)⟩

def cell (driver : Driver) (_ : Twist.Command) (t : Time) (a b c : Digit) : Tape :=
  let v := localRule (bit a) (bit b) (bit c)
  if tag b then
    if tag c then [datum (next t) (binary (if tag a then bit a else driver.fill (bit b)) true)]
    else if tag a then [datum (next t) (binary (driver.issue t (bit a)) true)]
    else if Well.probe t then marked v
    else [datum (next t) (binary v true)]
  else [datum (next t) (binary v false)]

def profile (d : Driver) : Profile := ⟨cell d,next⟩
abbrev Processor (d : Driver) := Engine (profile d)
abbrev Device := Processor correcting
def machine : Device := Well.engine (profile correcting) Spring.swap

theorem period : (Well.scanner machine).program.size=260000 := by
  have h (σ : Device) : (Well.scanner σ).program.size=σ.symbols.length*8 := rfl
  rw [h,show machine.symbols=Well.alphabet by rfl]
  rw [Well.alphabetLength]

theorem portNumber (b : Bool) : (Well.port machine b).val=b.toNat := by
  let t := Well.scanner machine
  change (t.position 0 (Token.ticket b))%t.size=b.toNat
  rw [Nat.mod_eq_of_lt (t.inside _ _),Tag.Table.position,
    show t.boundary 0=0 by rfl,Nat.zero_add]
  cases b <;> rfl

def info (x i : Nat) := binary (x.testBit i) (decide (i=2))
def write (t : Time) (x i : Nat) : Tape :=
  if i=2 ∧ Well.probe t then marked (x.testBit i) else [datum (next t) (info x i)]
def edit (t : Time) (e : Bool) (x : Nat) := Harbor.toggle (Well.probe t && e) x
def report (t : Time) (e : Bool) (x n : Nat) : Well.Event :=
  if 2<n ∧ Well.probe t then some (x.testBit 2,e) else none

theorem unchanged (t : Time) (e : Bool) (x i : Nat) (h : ¬(i=2 ∧ Well.probe t)) :
    info x i=info (edit t e x) i := by
  unfold info edit Harbor.toggle
  split
  · rename_i b
    have v := (Bool.and_eq_true_iff.mp b).1
    have p : 2≠i := fun l => h ⟨l.symm,v⟩
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    simp [p,Ne.symm p]
  rfl

theorem wrote {d : Driver} (σ : Processor d) (t : Time) (x : Nat) (e : Bool) (n : Nat) :
    Via σ (report t e x n) 1 (parts n (write t x)) 1
      (cells n (fun i => copyTo (next t) (info (edit t e x) i))) := by
  induction n with
  | zero => exact Well.via ((Well.scanner σ).empty 1)
  | succ n ih =>
    rw [Well.more,Well.longer,write]
    by_cases h : n=2 ∧ Well.probe t
    · obtain ⟨rfl,z⟩ := h
      have f := Well.probeTime z
      subst t
      have l : info (edit 27 e x) 2=binary (x.testBit 2 ^^ e) true := by
        cases e
        · rw [Bool.xor_false];rfl
        rw [info,edit,Harbor.toggle,if_pos (by decide),Nat.testBit_xor,Nat.testBit_two_pow]
        rfl
      rw [if_pos ⟨rfl,z⟩,l]
      exact (Well.issue σ _ _).pre ih
    have p : report t e x (n+1)=report t e x n := by
      unfold report
      by_cases q : Well.probe t
      · have k : n≠2 := fun v => h ⟨v,q⟩
        simp [q,show 2<n+1 ↔ 2<n by omega]
      simp [q]
    rw [if_neg h,p,unchanged t e x n h]
    exact ih.post (Well.constant _ _ _)

end Rule30.Watched.Control.Seven.Edge.Quay
