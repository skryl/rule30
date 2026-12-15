import Rule30.HiddenTileDrumBranch

/-! Finite certificate rules. References always point to earlier
nodes. No assumptions about the past can be used after a forward
step has changed the reference position. -/
namespace Rule30.HiddenTile.Drum.Absorb
open Center.Reverse (invert)
open Center.Reverse renaming word → segment

def raw (table k : Nat) := (table>>>(96*k))%2^96

def unpack (r : Nat) : Node :=
  ⟨r%128,(r>>>7)%16,(r>>>11)%32,(r>>>16)%16,(r>>>20)%4096,(r>>>80)%128,(r>>>87)%128⟩

def read (table k : Nat) := unpack (raw table k)
def child (r b : Nat) := (r>>>(40+10*b))%1024

def useAt (table k b p w g d z lo hi : Nat) : Bool :=
  let i := child (raw table k) b
  decide (i<k) && (read table i).covers p w g d z lo hi

def check (table k : Nat) : Bool :=
  let r := raw table k
  let a := read table k
  match (r>>>32)%4 with
  | 0 => decide ((a.phase=0 ∧ a.width=1 ∧ a.bits=1 ∧ a.low=90 ∧ a.high=90) ∨
      (a.phase=87 ∧ a.width=1 ∧ a.bits=1 ∧ a.low=94 ∧ a.high=94) ∨
      (a.phase=63 ∧ a.width=5 ∧ a.bits=6 ∧ a.low=98 ∧ a.high=98))
  | 1 => decide (∀ b : Fin 2, useAt table k b.val a.phase (a.width+1)
      a.guard a.wait (a.bits+2^a.width*b.val) a.low a.high=true)
  | 2 =>
      let m := (r>>>34)%16
      let v := next a.phase a.width a.bits
      decide (m≤a.width ∧ 1≤a.guard ∧ 7*m≤a.high+6 ∧ v%2^m=segment (field (a.phase+1)) (-1) m ∧
        useAt table k 0 ((a.phase+85+7*m)%91) (a.width-m) (a.guard+m-1) 0 (v>>>m)
          (a.low+6-7*m) (a.high+6-7*m)=true)
  | _ => decide (0<a.wait ∧ ∀ b : Fin 4, let y := invert a.bits b.val a.width
      legal ((a.phase+90)%91) y=true → useAt table k b.val
        ((a.phase+90)%91) (a.width+1) a.guard (a.wait-1) (y/2) 127 0=true)

def verified (table : Nat) : Nat → Bool
  | 0 => true
  | k+1 => check table k && verified table k

theorem sound {table k : Nat} (e : check table k=true)
    (a : ∀ i<k,(read table i).valid) : (read table k).valid := by
  have link {b p w g d z lo hi : Nat} (h : useAt table k b p w g d z lo hi=true) : Good p w g d z lo hi := by
    dsimp only [useAt] at h
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    exact Node.apply (a _ h.1) h.2
  dsimp only [check] at e
  unfold Node.valid
  split at e
  · rw [decide_eq_true_eq] at e
    rcases e with ⟨p,w,z,l,u⟩|⟨p,w,z,l,u⟩|⟨p,w,z,l,u⟩
    · rw [p,w,z,l,u];exact first
    · rw [p,w,z,l,u];exact second
    · rw [p,w,z,l,u];exact third
  · rw [decide_eq_true_eq] at e
    exact branch fun b => link (e b)
  · rw [decide_eq_true_eq] at e
    exact progress e.1 e.2.1 e.2.2.1 e.2.2.2.1 (link e.2.2.2.2)
  rw [decide_eq_true_eq] at e
  exact backward e.1 fun b h => link (e.2 b h)

theorem all {table n : Nat} (h : verified table n=true) : ∀ k<n,(read table k).valid := by
  induction n with
  | zero => intro k l;omega
  | succ n ih =>
    rw [verified,Bool.and_eq_true] at h
    intro k a
    by_cases c : k=n
    · rw [c]
      exact sound h.1 (ih h.2)
    exact ih h.2 _ (by omega)

def roots (table links n : Nat) := ∀ p : Fin 91, field p.val (-1)=false →
  let i := (links>>>(10*p.val))%1024
  i<n ∧ (read table i).covers p.val 1 16 9 (!field p.val 0).toNat 6 112=true

theorem completeness {table links n : Nat}
    (h : verified table n=true) (r : roots table links n) {p : Nat}
    (u : p<91) (l : field p (-1)=false) : Good p 1 16 9 (!field p 0).toNat 6 112 := by
  have y := r ⟨p,u⟩ l
  exact Node.apply (all h _ y.1) y.2

end Rule30.HiddenTile.Drum.Absorb
