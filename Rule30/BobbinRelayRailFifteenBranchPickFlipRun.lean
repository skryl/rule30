import Rule30.BobbinRelayRailFifteenBranchPickFlipLow
import Rule30.BobbinRelayRailFifteenBranchPickFlipHigh

/-!
A common readout plate accumulates the stored marker bit. Each
input pulse contributes a full output pulse. The final marker adds
either five or six pulses after a common cold trit. Spending five
returns to the ordinary unrotated counter.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

variable {x s : Tape} {n i : Nat} {b : Bool}

theorem base (h : At x n (mark b)) (w : Window x n 594 panel) :
    At x (n+594) (cold::train (5+b.toNat)) := by
  cases b
  · exact provenFor lastFive_ok (s:=pathLow) (w:=bits) h w checkedLow
  · exact provenFor lastFive_ok (s:=pathHigh) (w:=bits) h w checkedHigh

theorem add (h : At x n (line b i)) (w : Window x n 594 panel) :
    At x (n+594) (cold::train (i+(5+b.toNat))) := by
  induction i generalizing x with
  | zero => rw [Nat.zero_add];exact base h w
  | succ i ih =>
    obtain ⟨p,t⟩ := extra h
    have e : At x (n+594) (cold::pulse15.take 14) := (w.sweep p).trans cycle.1
    rw [Nat.succ_add]
    exact e.extend (b:=cold::train (i+(5+b.toNat))) (ih t (w.cycle p cycle.2))

theorem gain (h : At x n (incoming b i)) (w : Window x n 594 stock) :
    At x (n+594) (warm::cold::train (i+b.toNat+5)) := by
  obtain ⟨q,t⟩ := head h
  have v := w.send
  rw [q,stock,unpack] at v
  have r := add t v
  rw [show i+(5+b.toNat)=i+b.toNat+5 by omega] at r
  have a : state x (n+594)=warm := by
    rw [along,q,sameCarry (x:=drop x n) (y:=stock) (l:=594) w]
    decide +kernel
  unfold At at r ⊢
  rw [List.length_cons,trace,a]
  exact congrArg (List.cons warm) r

theorem selected (h : At x n (incoming b i)) (w : Window x n 594 stock) :
    Has (passes x 77) (n+594) (i+b.toNat) := by
  have a := At.take (a:=[warm,cold]) (b:=train (i+b.toNat+5)) (gain h w)
  have r := Has.drop (i:=i+b.toNat+5) (j:=5) a.2 (by omega)
  rw [←passes_add,Nat.add_sub_cancel] at r
  exact r

def front : Trace := warm::cold::(pulse15++four)
def feed (s : Tape) := Rec.concat stock 594 (fillTrace front s)

theorem loaded (h : At x n (incoming b i)) (e : drop x n=feed s) :
    Loaded (passes x 77) (n+594) (i+b.toNat) s := by
  have w : Window x n 594 stock := fun j l => (congrFun e j).trans (if_pos l)
  have a : At x (n+594) (front++train (i+b.toNat)) := gain h w
  exact ⟨a.take.2,restore front a.take.1 (by rw [Rec.split,e,feed,Rec.tail])⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
