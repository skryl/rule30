import Rule30.TrackFlagSlateWitness

/-! The clock serializes raw cell data. Every packet contains one
octal header digit and two octal data digits. Three boundary flags
identify the start of a row and the first and last packets. Nothing
in this format depends on the program or the input. -/
namespace Rule30.TrackFlag.Slate
set_option Elab.async false
set_option maxHeartbeats 2200000

def header (n x k : Nat) := (x/radix n^(k/n)%radix n)%8
def upper (n x k : Nat) := (x/radix n^(k/n)%radix n)/8/8^(k%n)%8
def lower (n x k : Nat) := (x/radix n^(k/n)/radix n%radix n)/8^(k%n)%8
def flags (n k : Nat) :=
  (decide (k%n=0)).toNat+2*(decide (k=0)).toNat+4*(decide (k+1=n*n)).toNat

def packet (n x k : Nat) :=
  header n x k+8*(upper n x k+8*(lower n x k+8*flags n k))

def unpack (s : State p) (z : Nat) : State p :=
  let u := if z/1024%2=1 then init p else s
  let v := if z/512%2=1 then start u (z%8) else u
  take v (z/8%8) (z/64%8)

def field (n x k : Nat) (s : State p) : State p :=
  let u := if k%n=0 then start s (header n x k) else s
  take u (upper n x k) (lower n x k)

theorem flagTable (b c d : Bool) :
    let z := b.toNat+2*c.toNat+4*d.toNat
    z<8 ∧ (z%2=1 ↔ b=true) ∧ (z/2%2=1 ↔ c=true) ∧ (z/4=1 ↔ d=true) := by
  decide +revert

theorem keys (n k : Nat) :
    let z := flags n k
    z<8 ∧ (z%2=1 ↔ k%n=0) ∧ (z/2%2=1 ↔ k=0) ∧ (z/4=1 ↔ k+1=n*n) := by
  simpa only [flags,decide_eq_true_eq] using
    flagTable (decide (k%n=0)) (decide (k=0)) (decide (k+1=n*n))

theorem bounded (n x k : Nat) : packet n x k<4096 := by
  have h := (keys n k).1
  unfold packet header upper lower
  omega

theorem slices (a b c d : Nat) (i : a<8) (j : b<8) (k : c<8) :
    let w := a+8*(b+8*(c+8*d))
    w%8=a ∧ w/8%8=b ∧ w/64%8=c ∧ w/512=d := by
  dsimp
  omega

theorem fields (n x k : Nat) (s : State p) :
    unpack s (packet n x k)=field n x k (if k=0 then init p else s) ∧
      (packet n x k/2048=1 ↔ k+1=n*n) := by
  have a : header n x k<8 := Nat.mod_lt _ (by decide)
  have b : upper n x k<8 := Nat.mod_lt _ (by decide)
  have c : lower n x k<8 := Nat.mod_lt _ (by decide)
  obtain ⟨u,v,w,y⟩ := slices _ _ _ (flags n k) a b c
  have g : (packet n x k/512%2=1 ↔ k%n=0) ∧
      (packet n x k/1024%2=1 ↔ k=0) ∧ (packet n x k/2048=1 ↔ k+1=n*n) := by
    unfold packet
    rw [y,show (1024:Nat)=512*2 from rfl,show (2048:Nat)=512*4 from rfl,
      ←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,y]
    exact (keys n k).2
  refine ⟨?_,g.2.2⟩
  simp only [unpack,g.1,g.2.1]
  rw [packet,u,v,w]
  rfl

end Rule30.TrackFlag.Slate
