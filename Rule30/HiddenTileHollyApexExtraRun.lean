import Rule30.HiddenTileHollyApexExtraMachine

/-! Start on the four initial sites, sweep twice, then pass through
the finite control sequence. No edits or external commands occur. -/
namespace Rule30.TagRelay.Apex.Bank.Extra
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open HiddenTile.Ivy.Fifo (line)
open Rule30.TagRelay.Apex.Beacon.Long (test)
set_option maxRecDepth 6500

def chain : Nat → Row
  | 0 => Bridge.drive pickup (supply 0)
  | n+1 => issue (chain n)
def board (r : Row) (v : Nibble) := Socket.board (chain 8) r v
def warm (k : Nat) := Socket.delay+Bank.period*k
def start := 306822
def arrival (k : Nat) := start+period*k
variable {x r : Row} {v : Nibble} {k t : Nat}

theorem stored (r : Row) (v : Nibble) (k : Nat) (l : k≤8) :
    Ready (run (board r v) (warm k)) (chain (8-k)) (phase (turn v k)) := by
  induction k with
  | zero =>
    rw [warm,Nat.mul_zero,Nat.add_zero]
    exact Socket.enters _ _ _
  | succ k ih =>
    have g := ih (by omega)
    rw [show 8-k=8-(k+1)+1 by omega,chain] at g
    rw [show warm (k+1)=warm k+Bank.period by rw [warm,warm,Nat.mul_succ,Nat.add_assoc],
      run_add,turn]
    exact advance g

theorem before (r : Row) (v : Nibble) (k : Nat) (l : k<8) :
    Ready (run (board r v) (warm k)) (issue (chain (7-k))) (phase (turn v k)) := by
  have g := stored r v k (by omega)
  rwa [show 8-k=7-k+1 by omega,chain] at g

theorem bits (r : Row) (v : Nibble) (k : Nat) (l : k≤8) :
    Cells (run (board r v) (warm k+663)) (turn v k) := by
  rw [run_add]
  by_cases h : k<8
  · exact read (before r v k h)
  have g := stored r v k l
  rw [show 8-k=0 by omega,chain] at g
  exact raw pickup g

theorem sweeps (r : Row) (v : Nibble) :
    atPop v 20=false::queue (decode (run (board r v) (warm 4+663))) ∧
    atPop v 40=false::ForwardLoom.Bobbin.Fifo.printed
      (Socket.bits (decode (run (board r v) (warm 8+663)))) := by
  rw [decoded (bits r v 4 (by decide)),decoded (bits r v 8 (by decide)),(round v).2.2.2.2]
  exact first v

theorem enters (r : Row) (v : Nibble) :
    Ready (run (board r v) start) (Stream.tape program 0) (mark 0 v) := by
  have g := stored r v 8 (by decide)
  rw [(round v).2.2.2.2,show 8-8=0 by decide,chain] at g
  have u := Bridge.send pickup g
  rw [←run_add] at u
  exact u

theorem visit (r : Row) (v : Nibble) (k : Nat) :
    Visit (run (board r v) (arrival k)) k v := by
  have z := Stream.resume (enters r v) k
  rw [(timeline v k).1,(timeline v k).2,←run_add] at z
  exact z

theorem observed (r : Row) (v : Nibble) (k : Nat) :
    run (board r v) (arrival k+2115) sensor=true ↔ atPop v (date k)=[] := by
  have z := Beacon.Long.frame (enters r v) fits k
  rw [(timeline v k).1,(timeline v k).2,←run_add] at z
  obtain ⟨d,h,_,_,p⟩ := z
  rw [arrival,run_add,p _ (by unfold Beacon.Long.length at h;omega),
    (by decide +kernel : ∀i : Nibble,Fixed.tone i 2115=true ↔ i=5),live,empty]

theorem after (r : Row) (v : Nibble) (t : Nat) :
    test 56 false (board r v) (start+t) ↔
      ∃k,t=period*k+2109 ∧ atPop v (date k)=[] := by
  rw [Beacon.Long.shift,Beacon.Long.stream (enters r v) fits]
  apply exists_congr
  intro k
  rw [(timeline v k).1,(timeline v k).2,live,empty]

end Rule30.TagRelay.Apex.Bank.Extra
