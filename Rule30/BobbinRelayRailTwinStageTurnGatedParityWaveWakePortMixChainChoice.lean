import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainHarvest

/-!
One time works for every selected lower logical coordinate.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def report (x : Row) (o : Int) (T n N r u : Nat) (w : Tape) :=
  rail x o (visit x o T n N r w+u) (↑(address x o T n)-4)

def Choice (x : Row) (o : Int) (T n N r u i : Nat) :=
  ∃a b,Write.Opposite b a n i ∧ report x o T n N r u a=true ∧ report x o T n N r u b=false

variable {x : Row} {o : Int} {T n N r u i k : Nat}

theorem shade (h : Drifted x o T) (l : k<2^n) (N r u : Nat) :
    report x o T n N r u (Write.Table x o T (warm x o T n N r) k)=
      crop x o (address x o T n) (warm x o T n N r+u) k := by
  let s := warm x o T n N r
  let w := Write.Table x o T s k
  have a : since x o T n≤s := by
    have g := Wire.since_le (x:=x) (o:=o) (T:=T) (n:=n+1) (Nat.le_succ n)
    unfold s warm
    omega
  have z := Write.injective h a _ k (index_lt x o T s w n) l (word h n N r w)
  unfold report visit crop
  dsimp only
  rw [z,show warm x o T n N r+4*k+u=warm x o T n N r+u+4*k by omega]

theorem other {a b : Tape} (h : Write.Opposite b a n i) :
    Write.Opposite a b n i := by
  intro j l
  rw [←congrFun (Write.cancel a i) j]
  unfold Write.flip
  rw [h j l]
  rfl

theorem selectable (h : Drifted x o T) (N r u : Nat) :
    ∃e≤2,∀i<n,Choice x o T n N r (u+e) i := by
  let s := warm x o T n N r
  have g : since x o T (n+1)≤s := by unfold s warm;omega
  have l := ready g n (Nat.lt_succ_self _)
  have q : Toggle x o (address x o T n) (readyAt x o T n) (4*2^n) := by
    rw [←interval]
    exact (taps h n).2.2.2
  obtain ⟨e,v,a⟩ := harvest q (show readyAt x o T n≤s+u by omega)
  rw [Nat.add_assoc s] at a
  refine ⟨e,v,?_⟩
  intro i m
  have j := Wire.since_le (x:=x) (o:=o) (T:=T) (n:=n+1) (Nat.le_succ n)
  obtain ⟨f,b,w⟩ := Write.pairings h (show since x o T n≤s by omega) i m
  obtain ⟨k,p,d⟩ := Write.sensitive b a
  have y := shade h (b k p).1 N r (u+e)
  have z := shade h p N r (u+e)
  let C := crop x o (address x o T n) (s+(u+e))
  cases A : C (f k) <;> cases B : C k
  · exact False.elim (d (A.trans B.symm))
  · exact ⟨_,_,w k,z.trans B,y.trans A⟩
  · exact ⟨_,_,other (w k),y.trans A,z.trans B⟩
  exact False.elim (d (A.trans B.symm))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
