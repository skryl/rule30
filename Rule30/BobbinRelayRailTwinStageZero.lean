import Rule30.BobbinRelayRailTwinStageRun
import Rule30.BobbinRelayRailTwinBoundary

/-!
A 44-ray adapter converts zero versus positive at an arbitrary short
counter directly to the persistent rear selector. The front selector
remains a separate raw bit. There is no record choice based on that test.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Zero
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def bits (a : Bool) : Nat := 0x44895fbf7c ^^^ (a.toNat <<< 23)
def plate (a : Bool) : Tape := (bits a).testBit
def stock (a : Bool) (s : Tape) := Rec.concat (plate a) 44 (Repeat.unscan before s)

theorem pin (a v : Bool) (s : Tape) : replace (stock a s) 23 v=stock v s := by
  have same (a v : Bool) (i : Fin 44) : i.val≠23 → plate a i.val=plate v i.val := by
    decide +revert +kernel
  funext i
  rw [replace,stock,stock,Rec.concat,Rec.concat]
  split
  · subst i;cases v <;> rfl
  split
  · exact same a v ⟨i,by assumption⟩ (by assumption)
  rfl

variable {x s : Tape} {n i : Nat} {a : Bool}

theorem live (h : At x n (Short.line i)) (w : Window x n 44 (plate a)) :
    At x (n+44) (Stage.tail (i==0)) := by
  cases i with
  | zero =>
    have t : At x n (Short.mark.take 10) :=
      (At.take (a:=Short.mark.take 10) (b:=Short.mark.drop 10) h).1
    apply (w.sweep t).trans
    cases a <;> decide +kernel
  | succ i =>
    have t : At x n (pulse.take 5) :=
      (At.take (a:=pulse.take 5) (b:=pulse.drop 5) (Short.extra h).1).1
    change At x (n+44) (Stage.tail false)
    apply (w.sweep t).trans
    cases a <;> decide +kernel

theorem front (w : Window x n 44 (plate a)) :
    Future x (n+44) (before.reverse++marker a) := by
  have l : Live.fits 42 (bits a) (before.reverse++marker a)=true := by
    cases a <;> decide +kernel
  have e := Live.fits_ok (x:=plate a) (by intro i _;rw [Nat.zero_add];rfl) l
  rw [Future,Boundary.output w (by cases a <;> decide)]
  exact e

theorem launch (h : At x n (Short.line i)) (e : drop x n=stock a s) :
    Pair (steps x 13) (n+44) (marker a) (rear (i==0)) 0 0 ∧
    drop (steps x 13) (n+44)=s := by
  have w : Window x n 44 (plate a) := fun u l => (congrFun e u).trans (if_pos l)
  obtain ⟨u,t⟩ := Live.split (front w)
  have g : At (steps x 13) (n+44) (rear (i==0)) := by
    refine u.extend (b:=Stage.tail (i==0)) ?_
    rw [reverse_cancel]
    exact live h w
  have q := (At.take (a:=pulse.take 4) (b:=before.drop 4) u).1
  refine ⟨⟨⟨rfl,q,rfl,t⟩,g⟩,?_⟩
  change trace (steps x 13) (n+44) 13=before at u
  rw [Repeat.before,u,Rec.split,e,stock,Rec.tail,Repeat.packed]

theorem execute (k : Nat) (h : At x n (Short.line i)) (e : drop x n=stock a (Stage.load k s)) :
    Pair (steps x 13) (n+44+2932*k) (marker a) (rear (i==0)) (132*k) (rate (i==0)*k) ∧
    drop (steps x 13) (n+44+2932*k)=s := by
  obtain ⟨p,u⟩ := launch h e
  have q := iterate (k:=k) (s:=s) (w:=record) (l:=2932) (p:=132) (q:=rate (i==0))
    (fun hn r v => advance hn r v) (by omega) p u
  simpa only [Nat.zero_add] using q

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Zero
